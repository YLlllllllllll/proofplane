"""Unit, Upstream-Bug-Reproduction, and Hostile-Boundary Tests for ProofPlane v5.0."""

from __future__ import annotations

import math
from pathlib import Path

import pytest

from proofplane import (
    BankerDecision,
    BreakerPhase,
    DecisionBlackBox,
    ElasticAction,
    LeasePhase,
    ResumeAction,
    TraceCertifier,
    VerifiedBankerGate,
    VerifiedCircuitBreaker,
    VerifiedElasticController,
    VerifiedLeaseEntry,
    VerifiedLeaseTable,
    VerifiedRecoveryLatch,
    banker_decide,
    boundary_allow_hop,
)


def test_cb_blocks_stale_pre_outage_success_vllm_76277_and_sglang_60209() -> None:
    """Reproduces vLLM #76277 & SGLang #60209: late pre-outage success must NEVER close OPEN breaker."""
    cb = VerifiedCircuitBreaker(max_failures=2, cooldown_ms=30_000)
    ok0, ep0 = cb.allow(100)
    assert ok0 and ep0 == 0

    cb.record_failure(ep0, True, 110)
    cb.record_failure(ep0, True, 120)
    assert cb.phase == BreakerPhase.OPEN and cb.is_open and cb.epoch == 1

    # Pre-outage in-flight request completes with ep0 < cb.epoch: MUST NOT close OPEN breaker!
    assert cb.record_success(ep0) is False
    assert cb.phase == BreakerPhase.OPEN
    # Even a current-epoch record_success while OPEN cannot close without half-open probe!
    assert cb.record_success(cb.epoch) is False
    assert cb.phase == BreakerPhase.OPEN


def test_cb_bounded_cooldown_and_single_probe_lmcache_7686() -> None:
    """Reproduces LMCache #7686: OPEN breaker recovers via single half-open probe after cooldown."""
    cb = VerifiedCircuitBreaker(max_failures=2, cooldown_ms=10_000)
    cb.record_failure(0, True, 1_000)
    cb.record_failure(0, True, 1_000)
    assert cb.is_open and cb.open_until_ms == 11_000

    # Before cooldown: fail fast
    assert cb.allow(10_999)[0] is False

    # At cooldown expiry: admit exactly ONE half-open probe; concurrent callers fail fast!
    ok1, probe_ep = cb.allow(11_000)
    assert ok1 is True and cb.phase == BreakerPhase.HALF_OPEN and cb.probe_in_flight == 1
    assert cb.allow(11_001)[0] is False

    # If probe fails, re-open with fresh cooldown; if next probe succeeds, close cleanly!
    cb.record_failure(probe_ep, True, 11_050)
    assert cb.phase == BreakerPhase.OPEN and cb.open_until_ms == 21_050

    ok2, probe_ep2 = cb.allow(21_050)
    assert ok2 is True and cb.phase == BreakerPhase.HALF_OPEN
    assert cb.record_success(probe_ep2) is True
    assert cb.phase == BreakerPhase.CLOSED and cb.failures == 0


def test_cb_ignores_client_4xx_and_disconnect_dynamo_21330() -> None:
    """Reproduces Dynamo #21330 & SGLang #60209 ClientDisconnect: non-faults never trip breaker."""
    cb = VerifiedCircuitBreaker(max_failures=2, cooldown_ms=30_000)
    for t in range(100):
        assert cb.record_failure(cb.epoch, False, 1_000 + t) is False
    assert cb.phase == BreakerPhase.CLOSED and cb.failures == 0


def test_lease_prevents_rdma_waf_lmcache_7674_and_orphan_vllm_76158() -> None:
    """Reproduces LMCache #7674 (no free while DMA in-flight) & vLLM #76158 (bounded TTL sweep)."""
    table = VerifiedLeaseTable()
    granted, poisoned = table.acquire(42, owner_id=7, now_ms=1_000, ttl_ms=5_000)
    assert granted and not poisoned
    assert table.start_dma(42, caller_id=7) is True

    # Non-owner cannot release or start DMA (Law A1)
    assert table.release(42, caller_id=99) is False
    assert table.start_dma(42, caller_id=99) is False

    # Timeout expiry while DMA is in-flight MUST NOT physically free (Law A1 -> draining)!
    assert table.expire_sweep(now_ms=10_000) == []
    entry = table.get(42)
    assert entry is not None and entry.phase == LeasePhase.DRAINING and entry.in_flight_dma == 1

    # Physical free happens ONLY when finish_dma drains in_flight_dma to 0!
    assert table.finish_dma(42) is True
    assert len(table) == 0

    # Idle orphan is reclaimed cleanly once TTL expires (vLLM #76158)
    table.acquire(99, owner_id=8, now_ms=2_000, ttl_ms=3_000)
    assert table.expire_sweep(now_ms=4_999) == []
    assert table.expire_sweep(now_ms=5_000) == [99]
    assert len(table) == 0


def test_lease_fail_closed_inflight_collision_and_preserve_concluded_sglang_60208() -> None:
    """Reproduces SGLang #60208: in-flight collision fails closed; concluded owner preserved."""
    # Case 1: in-flight collision fails closed without stealing owner
    e = VerifiedLeaseEntry()
    assert e.acquire(1, 100, 5_000) == (True, False)
    assert e.acquire(2, 101, 5_000) == (False, True)
    assert e.phase == LeasePhase.FAILED and e.owner_id == 1

    # Case 2: concluded owner is NOT clobbered by duplicate
    e2 = VerifiedLeaseEntry()
    assert e2.acquire(1, 100, 5_000) == (True, False)
    assert e2.conclude(1) is True
    assert e2.phase == LeasePhase.CONCLUDED
    assert e2.acquire(2, 102, 5_000) == (False, False)
    assert e2.phase == LeasePhase.CONCLUDED and e2.owner_id == 1


def test_banker_empty_cluster_progress_and_u64_overflow_safety() -> None:
    """Reproduces Dynamo DYN-V43-2 emptyBypass + Law A6 NaN/Inf/UInt64 overflow immunity."""
    gate = VerifiedBankerGate(max_slots=32)
    # Empty cluster admits oversized prompt (zero deadlock!)
    assert gate.decide(0, 0, 10**12, 1_000, 0, scrape_ok=True) == BankerDecision.ADMIT_EMPTY_BYPASS
    # Non-empty enforces conservation
    assert gate.decide(800, 100, 200, 1_000, 1, scrape_ok=True) == BankerDecision.DENY_KV
    assert gate.decide(800, 100, 100, 1_000, 1, scrape_ok=True) == BankerDecision.ADMIT_NORMAL
    # UInt64 overflow attack: used + pending + need would wrap around in naive uint64_t!
    u64_max = (1 << 64) - 1
    assert banker_decide(u64_max - 10, 20, 20, u64_max, 1, 32, True) == BankerDecision.DENY_KV
    # Hostile Law A6 boundary values fail closed cleanly without crashing!
    for bad in (float("nan"), float("inf"), float("-inf"), -1, None):
        assert banker_decide(bad, 0, 10, 1000, 0, 32, True) == BankerDecision.DENY_SCRAPE


def test_elastic_controller_floor_hysteresis_drain_and_nan() -> None:
    """Verifies Law A5 hysteresis deadband, D-floor, drain gate, conservation, and NaN fail-closed."""
    ec = VerifiedElasticController(
        n_prefill=4, n_decode=4, d_floor=3, p_floor=2,
        expand_max_milli=480, reclaim_min_milli=550, cooldown_ms=60_000,
    )
    # Drain blocks expandP
    assert ec.step(0.30, 5_000, 2_000, 1_000, 1) == ElasticAction.HOLD
    # Valid expandP respects D-floor (4 -> 3)
    assert ec.step(0.30, 5_000, 2_000, 1_000, 0) == ElasticAction.EXPAND_P
    assert (ec.n_prefill, ec.n_decode) == (5, 3)
    # Cannot cross d_floor=3 even after cooldown
    assert ec.step(0.10, 9_000, 2_000, 90_000, 0) == ElasticAction.HOLD
    assert ec.n_decode == 3
    # Deadband (0.51 between 0.48 and 0.55) holds
    assert ec.step(0.51, 9_000, 2_000, 90_000, 0) == ElasticAction.HOLD
    # NaN fails closed to high milli -> triggers safe reclaimD (never unsafe expandP!)
    act_nan = ec.step(float("nan"), 9_000, 2_000, 90_000, 0)
    assert act_nan == ElasticAction.RECLAIM_D and (ec.n_prefill, ec.n_decode) == (4, 4)
    # Invalid config (expand_max >= reclaim_min) fails closed to HOLD
    bad_ec = VerifiedElasticController(expand_max_milli=600, reclaim_min_milli=550)
    assert bad_ec.step(0.10, 9_000, 2_000, 1_000, 0) == ElasticAction.HOLD


def test_recovery_latch_commit_before_release_dynamo_21331() -> None:
    """Reproduces Dynamo #21331: transient registration error stays retryable until commit."""
    rl = VerifiedRecoveryLatch()
    rl.begin_pause()
    rl.mark_unregistered()

    act1, g1 = rl.begin_resume()
    assert act1 == ResumeAction.RESUME_ENGINE_AND_REGISTER
    # Transient etcd/NATS error!
    rl.fail_register(g1)
    assert rl.endpoint_unregistered == 1 and rl.reject_new == 1

    # Retry MUST NOT early-return ALREADY_SERVING, and skips redundant engine resume!
    act2, g2 = rl.begin_resume()
    assert act2 == ResumeAction.REGISTER_ONLY and g2 > g1
    # Stale async commit from g1 is ignored (Law A2)
    assert rl.commit_registered(g1) is False
    assert rl.endpoint_unregistered == 1
    # Matching commit from g2 completes recovery
    assert rl.commit_registered(g2) is True
    assert rl.phase == 0 and rl.endpoint_unregistered == 0 and rl.reject_new == 0
    assert rl.begin_resume()[0] == ResumeAction.ALREADY_SERVING


def test_boundary_hop_and_blackbox_trace_certifier(tmp_path: Path) -> None:
    assert boundary_allow_hop(0, 1) is True
    assert boundary_allow_hop(1, 1) is False
    assert boundary_allow_hop(-1, 1) is False
    assert boundary_allow_hop(-(1 << 40), 1) is False

    bb = DecisionBlackBox(capacity=64)
    for used, need in [(100, 200), (900, 200), (0, 50_000)]:
        d = banker_decide(used, 0, need, 1000, 0 if used == 0 else 1, 16, True)
        bb.record("A1/A3", "banker_decide", [used, 0, need, 1000, 0 if used == 0 else 1, 16, True], d, d > 1)
    trace_file = tmp_path / "trace.jsonl"
    assert bb.dump_jsonl(trace_file) == 3
    report = TraceCertifier.certify_jsonl(trace_file)
    assert report["checked"] == 3 and report["mismatches"] == 0 and report["parity_pct"] == 100.0
