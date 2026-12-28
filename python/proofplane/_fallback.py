"""Pure-Python reference oracle matching ProofPlane Lean 4 specifications.

Used for:
1. Cedar-style Differential Random Testing (DRT) against the Lean 4 compiled C-API extension;
2. Apples-to-apples latency & throughput microbenchmarks (Lean 4 native vs. pure Python).
"""

from __future__ import annotations

import math

UINT64_MAX = (1 << 64) - 1
UINT32_MAX = (1 << 32) - 1


def _sat_u64(v: object) -> tuple[bool, int]:
    if isinstance(v, bool):
        return True, int(v)
    if isinstance(v, int):
        if v < 0:
            return False, 0
        if v > UINT64_MAX:
            return False, UINT64_MAX
        return True, v
    if isinstance(v, float):
        if not math.isfinite(v) or v < 0.0:
            return False, 0
        if v >= float(UINT64_MAX):
            return True, UINT64_MAX
        return True, int(v)
    return False, 0


def _ratio_to_milli(v: object) -> int:
    if isinstance(v, bool):
        return int(v)
    if isinstance(v, int):
        if v < 0:
            return UINT32_MAX
        return min(v, UINT32_MAX)
    if isinstance(v, float):
        if not math.isfinite(v) or v < 0.0:
            return UINT32_MAX
        scaled = math.ceil(v * 1000.0)
        return min(scaled, UINT32_MAX)
    return UINT32_MAX


def _sat_add_u64(a: int, b: int) -> int:
    s = a + b
    return UINT64_MAX if s > UINT64_MAX else s


class PyCircuitBreaker:
    """Pure-Python equivalent of VerifiedCircuitBreaker."""

    def __init__(self, max_failures: int = 3, cooldown_ms: int = 30000) -> None:
        self.phase = 0
        self.probe_in_flight = 0
        self.failures = 0
        self.max_failures = min(max(1, int(max_failures)), 65535)
        self.epoch = 0
        self.open_until_ms = 0
        self.cooldown_ms = int(cooldown_ms) & UINT64_MAX

    @property
    def is_open(self) -> bool:
        return self.phase == 1

    def allow(self, now_ms: int) -> tuple[bool, int]:
        ok, now = _sat_u64(now_ms)
        if not ok:
            return False, self.epoch
        if self.phase == 0:
            return True, self.epoch
        if self.phase == 1:
            if now < self.open_until_ms:
                return False, self.epoch
            self.phase = 2
            self.probe_in_flight = 1
            self.epoch = (self.epoch + 1) & UINT32_MAX
            self.open_until_ms = _sat_add_u64(now, self.cooldown_ms)
            return True, self.epoch
        if self.probe_in_flight:
            return False, self.epoch
        self.probe_in_flight = 1
        self.epoch = (self.epoch + 1) & UINT32_MAX
        self.open_until_ms = _sat_add_u64(now, self.cooldown_ms)
        return True, self.epoch

    def record_success(self, msg_epoch: int) -> bool:
        if msg_epoch < 0 or msg_epoch > UINT32_MAX:
            return False
        if msg_epoch < self.epoch:
            return False
        if self.phase == 1:
            return False
        if self.phase == 0:
            self.failures = 0
            self.open_until_ms = 0
            return True
        self.phase = 0
        self.probe_in_flight = 0
        self.failures = 0
        self.epoch = (self.epoch + 1) & UINT32_MAX
        self.open_until_ms = 0
        return True

    def record_failure(self, msg_epoch: int, is_fault: bool, now_ms: int) -> bool:
        if msg_epoch < 0 or msg_epoch > UINT32_MAX:
            return False
        if not is_fault or msg_epoch < self.epoch:
            return False
        ok, now = _sat_u64(now_ms)
        if not ok:
            now = self.open_until_ms
        f_next = 65535 if self.failures == 65535 else self.failures + 1
        if self.phase in (1, 2):
            self.phase = 1
            self.probe_in_flight = 0
            self.failures = f_next
            self.epoch = (self.epoch + 1) & UINT32_MAX
            self.open_until_ms = _sat_add_u64(now, self.cooldown_ms)
            return True
        self.failures = f_next
        if f_next >= self.max_failures:
            self.phase = 1
            self.probe_in_flight = 0
            self.epoch = (self.epoch + 1) & UINT32_MAX
            self.open_until_ms = _sat_add_u64(now, self.cooldown_ms)
        return True


class PyLeaseEntry:
    """Pure-Python equivalent of VerifiedLeaseEntry."""

    def __init__(self) -> None:
        self.phase = 0
        self.in_flight_dma = 0
        self.owner_id = 0
        self.created_ms = 0
        self.ttl_ms = 0

    def acquire(self, req_owner: int, now_ms: int, ttl_ms: int) -> tuple[bool, bool]:
        ok1, now = _sat_u64(now_ms)
        ok2, ttl = _sat_u64(ttl_ms)
        if not ok1 or not ok2:
            return False, False
        req_owner &= UINT32_MAX
        if self.phase == 0:
            self.phase = 1
            self.in_flight_dma = 0
            self.owner_id = req_owner
            self.created_ms = now
            self.ttl_ms = ttl
            return True, False
        if self.phase in (1, 2):
            self.phase = 3
            return False, True
        return False, False

    def start_dma(self, caller: int) -> bool:
        caller &= UINT32_MAX
        if self.phase == 1 and caller == self.owner_id and self.in_flight_dma < 65535:
            self.in_flight_dma += 1
            return True
        return False

    def finish_dma(self) -> bool:
        if self.in_flight_dma == 0:
            return False
        self.in_flight_dma -= 1
        if self.in_flight_dma == 0 and self.phase == 2:
            self.phase = 0
            self.owner_id = 0
            self.created_ms = 0
            self.ttl_ms = 0
            return True
        return False

    def conclude(self, caller: int) -> bool:
        caller &= UINT32_MAX
        if self.phase == 1 and caller == self.owner_id and self.in_flight_dma == 0:
            self.phase = 4
            return True
        return False

    def release(self, caller: int) -> bool:
        caller &= UINT32_MAX
        if self.phase == 0 or caller != self.owner_id:
            return False
        if self.in_flight_dma > 0:
            self.phase = 2
            return False
        self.phase = 0
        self.owner_id = 0
        self.created_ms = 0
        self.ttl_ms = 0
        return True

    def expire(self, now_ms: int) -> bool:
        ok, now = _sat_u64(now_ms)
        if not ok:
            return False
        if (
            self.phase == 0
            or self.ttl_ms == 0
            or now < self.created_ms
            or (now - self.created_ms) < self.ttl_ms
        ):
            return False
        if self.in_flight_dma > 0:
            self.phase = 2
            return False
        self.phase = 0
        self.owner_id = 0
        self.created_ms = 0
        self.ttl_ms = 0
        return True


def py_banker_decide(
    used_kv: int,
    pending_kv: int,
    need_kv: int,
    safe_cap: int,
    inflight: int,
    max_slots: int,
    scrape_ok: bool,
) -> int:
    ok0, used = _sat_u64(used_kv)
    ok1, pend = _sat_u64(pending_kv)
    ok2, need = _sat_u64(need_kv)
    ok3, cap = _sat_u64(safe_cap)
    ok4, inf = _sat_u64(inflight)
    ok5, maxs = _sat_u64(max_slots)
    if not (ok0 and ok1 and ok2 and ok3 and ok4 and ok5):
        return 2
    inf = min(inf, UINT32_MAX)
    maxs = min(maxs, UINT32_MAX)
    if not scrape_ok or cap == 0 or maxs == 0:
        return 2
    if inf >= maxs:
        return 3
    if used == 0 and pend == 0 and inf == 0:
        return 1
    if used + pend + need <= cap:
        return 0
    return 4


class PyElasticController:
    """Pure-Python equivalent of VerifiedElasticController."""

    def __init__(
        self,
        n_prefill: int = 4,
        n_decode: int = 4,
        d_floor: int = 3,
        p_floor: int = 1,
        expand_max_milli: int = 480,
        reclaim_min_milli: int = 550,
        cooldown_ms: int = 60000,
    ) -> None:
        self.n_prefill = n_prefill & 0xFFFF
        self.n_decode = n_decode & 0xFFFF
        self.d_floor = d_floor & 0xFFFF
        self.p_floor = p_floor & 0xFFFF
        self.expand_max_milli = expand_max_milli & UINT32_MAX
        self.reclaim_min_milli = reclaim_min_milli & UINT32_MAX
        self.cooldown_ms = cooldown_ms & UINT64_MAX
        self.cooldown_until_ms = 0

    def step(
        self,
        d_kv_ratio_or_milli: float | int,
        p_wait_ms: int,
        p_trig_ms: int,
        now_ms: int,
        draining: int,
    ) -> int:
        d_kv = _ratio_to_milli(d_kv_ratio_or_milli)
        ok1, p_wait = _sat_u64(p_wait_ms)
        ok2, p_trig = _sat_u64(p_trig_ms)
        ok3, now = _sat_u64(now_ms)
        ok4, dr = _sat_u64(draining)
        if not (ok1 and ok2 and ok3 and ok4):
            return 0
        dr16 = min(dr, 65535)
        if self.expand_max_milli >= self.reclaim_min_milli:
            return 0
        if d_kv >= self.reclaim_min_milli and self.n_prefill > self.p_floor:
            self.n_prefill -= 1
            self.n_decode = (self.n_decode + 1) & 0xFFFF
            self.cooldown_until_ms = _sat_add_u64(now, self.cooldown_ms)
            return 2
        if (
            now >= self.cooldown_until_ms
            and dr16 == 0
            and self.n_decode > self.d_floor
            and p_wait >= p_trig
            and d_kv <= self.expand_max_milli
        ):
            self.n_prefill = (self.n_prefill + 1) & 0xFFFF
            self.n_decode -= 1
            self.cooldown_until_ms = _sat_add_u64(now, self.cooldown_ms)
            return 1
        return 0


class PyRecoveryLatch:
    """Pure-Python equivalent of VerifiedRecoveryLatch."""

    def __init__(self) -> None:
        self.phase = 0
        self.endpoint_unregistered = 0
        self.reject_new = 0
        self.generation = 0

    def begin_pause(self) -> int:
        self.phase = 1
        self.reject_new = 1
        self.generation = (self.generation + 1) & UINT32_MAX
        return self.generation

    def mark_unregistered(self) -> None:
        self.endpoint_unregistered = 1

    def begin_resume(self) -> tuple[int, int]:
        if self.phase == 0 and self.endpoint_unregistered == 0 and self.reject_new == 0:
            return 0, self.generation
        act = 1 if self.phase == 1 else 2
        self.phase = 2
        self.generation = (self.generation + 1) & UINT32_MAX
        return act, self.generation

    def commit_registered(self, attempt_gen: int) -> bool:
        if attempt_gen < 0 or attempt_gen > UINT32_MAX:
            return False
        if attempt_gen < self.generation:
            return False
        if self.phase == 2:
            self.phase = 0
            self.endpoint_unregistered = 0
            self.reject_new = 0
            self.generation = (self.generation + 1) & UINT32_MAX
            return True
        return False

    def fail_register(self, attempt_gen: int) -> None:
        if attempt_gen < 0 or attempt_gen > UINT32_MAX:
            return
        if attempt_gen < self.generation:
            return
        self.phase = 2
