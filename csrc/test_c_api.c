/*
 * ProofPlane v5.1 — Native C99 ABI Verification Suite
 * Directly links against 13.9 KB statically-linked libproofplane.so (Lean 4 C-IR).
 */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "proofplane.h"

static void test_circuit_breaker(void) {
    /* A2: OPEN breaker immune to stale and current recordSuccess */
    uint64_t w = pp_cb_record_success(1 /*open*/, 0, 5, 10, 10);
    assert(pp_cb_phase(w) == 1);
    assert(pp_cb_failures(w) == 5);
    assert(pp_cb_epoch(w) == 10);

    /* A6: Non-fault (client 4xx, is_fault=0) NEVER mutates breaker */
    w = pp_cb_record_failure(0 /*closed*/, 0, 0 /*not fault*/, 2, 3, 7, 7);
    assert(pp_cb_phase(w) == 0);
    assert(pp_cb_failures(w) == 2);
    assert(pp_cb_epoch(w) == 7);

    /* A3: Single-probe exclusivity in HALF_OPEN */
    w = pp_cb_allow(1 /*open*/, 0, 3, 1, 1000, 1500);
    assert(pp_cb_decision(w) == 2 /*probe_admitted*/);
    assert(pp_cb_phase(w) == 2 /*half_open*/);
    assert(pp_cb_probe(w) == 1);
    assert(pp_cb_epoch(w) == 2);

    uint64_t w2 = pp_cb_allow(2 /*half_open*/, 1 /*probe in flight*/, 3, 2, 2500, 1600);
    assert(pp_cb_decision(w2) == 0 /*denied*/);
    assert(pp_cb_phase(w2) == 2);
    assert(pp_cb_probe(w2) == 1);

    /* A2: Stale probe failure rejected */
    uint64_t w3 = pp_cb_record_failure(2, 1, 1, 3, 3, 2, 1 /*stale*/);
    assert(pp_cb_phase(w3) == 2);
    assert(pp_cb_epoch(w3) == 2);

    /* Current probe success closes breaker and bumps epoch */
    uint64_t w4 = pp_cb_record_success(2, 1, 3, 2, 2);
    assert(pp_cb_phase(w4) == 0 /*closed*/);
    assert(pp_cb_failures(w4) == 0);
    assert(pp_cb_epoch(w4) == 3);
}

static void test_lease_table(void) {
    /* A1: Acquire -> StartDMA -> Release must transition to DRAINING, NEVER FREE */
    uint64_t w = pp_lease_acquire(0 /*free*/, 0, 0, 42);
    assert(pp_lease_flag(w) == 1);
    assert(pp_lease_phase(w) == 1 /*active*/);
    assert(pp_lease_owner(w) == 42);

    w = pp_lease_start_dma(1, 0, 42, 42);
    assert(pp_lease_flag(w) == 1);
    assert(pp_lease_inflight(w) == 1);

    /* Wrong owner cannot release */
    uint64_t w_bad = pp_lease_release(1, 1, 42, 99);
    assert(pp_lease_flag(w_bad) == 0);
    assert(pp_lease_phase(w_bad) == 1);

    /* Right owner release with in_flight=1 -> DRAINING, NOT FREE! */
    w = pp_lease_release(1, 1, 42, 42);
    assert(pp_lease_flag(w) == 0 /*cannot free yet*/);
    assert(pp_lease_phase(w) == 2 /*draining*/);
    assert(pp_lease_inflight(w) == 1);

    /* A6: Duplicate acquire on in-flight entry poisons to FAILED */
    uint64_t w_dup = pp_lease_acquire(2 /*draining*/, 1, 42, 77);
    assert(pp_lease_flag(w_dup) == 0);
    assert(pp_lease_poisoned(w_dup) == 1);
    assert(pp_lease_phase(w_dup) == 3 /*failed*/);

    /* Finish DMA frees draining slot */
    w = pp_lease_finish_dma(2 /*draining*/, 1, 42);
    assert(pp_lease_flag(w) == 1 /*can free now*/);
    assert(pp_lease_phase(w) == 0 /*free*/);
    assert(pp_lease_inflight(w) == 0);
}

static void test_banker_gate(void) {
    /* A6: Bad scrape fails closed */
    assert(pp_banker_decide(0, 0, 100, 1000, 0, 64, 0) == 2 /*deny_scrape*/);

    /* A3: Empty cluster admits oversized prompt (deadlock prevention) */
    assert(pp_banker_decide(0, 0, 999999, 1000, 0, 64, 1) == 1 /*admit_empty_bypass*/);

    /* A1: Overflow-free UInt64 conservation at UINT64_MAX boundary! */
    assert(pp_banker_decide(UINT64_MAX - 5, 10, 1, UINT64_MAX, 1, 64, 1) == 4 /*deny_kv*/);
    assert(pp_banker_decide(UINT64_MAX - 10, 5, 5, UINT64_MAX, 1, 64, 1) == 0 /*admit_normal*/);
    assert(pp_banker_decide(UINT64_MAX - 10, 5, 6, UINT64_MAX, 1, 64, 1) == 4 /*deny_kv*/);

    /* Slot saturation */
    assert(pp_banker_decide(10, 10, 10, 1000, 64, 64, 1) == 3 /*deny_slots*/);
}

static void test_elastic_controller(void) {
    /* A5: Bad deadband (expandMax >= reclaimMin) fails closed -> HOLD */
    uint64_t w = pp_elastic_step(40, 24, 24, 16, 0, 500, 750, 750, 20000, 1000, 0, 10000);
    assert(pp_elastic_action(w) == 0 /*hold*/);
    assert(pp_elastic_np(w) == 40 && pp_elastic_nd(w) == 24);

    /* A5: At d_floor (24 == 24), expand_p is strictly blocked */
    w = pp_elastic_step(40, 24, 24, 16, 0, 300, 600, 800, 20000, 1000, 0, 10000);
    assert(pp_elastic_action(w) == 0 /*hold*/);
    assert(pp_elastic_nd(w) == 24);

    /* Valid expand_p when nD > dFloor and dKv <= expandMax */
    w = pp_elastic_step(32, 32, 24, 16, 0, 300, 600, 800, 5000, 1000, 0, 10000);
    assert(pp_elastic_action(w) == 1 /*expand_p*/);
    assert(pp_elastic_np(w) == 33 && pp_elastic_nd(w) == 31);
    assert(pp_elastic_arm_cd(w) == 1);

    /* Valid reclaim_d when dKv >= reclaimMin and nP > pFloor */
    w = pp_elastic_step(40, 24, 24, 16, 0, 850, 600, 800, 5000, 1000, 0, 10000);
    assert(pp_elastic_action(w) == 2 /*reclaim_d*/);
    assert(pp_elastic_np(w) == 39 && pp_elastic_nd(w) == 25);
}

static void test_recovery_latch(void) {
    /* A4: Pause -> Unregistered -> Resume -> FailRegister -> Retry -> Commit */
    uint64_t w = pp_latch_begin_pause(0, 1);
    assert(pp_latch_phase(w) == 1 /*paused*/);
    assert(pp_latch_rej(w) == 1);
    assert(pp_latch_gen(w) == 2);

    w = pp_latch_mark_unregistered(1, 1, 2);
    assert(pp_latch_unreg(w) == 1);

    w = pp_latch_begin_resume(1, 1, 1, 2);
    assert(pp_latch_action(w) == 1 /*resume_engine_and_register*/);
    assert(pp_latch_phase(w) == 2 /*resuming*/);
    uint32_t g3 = pp_latch_gen(w);
    assert(g3 == 3);

    /* Transient registration failure keeps phase=2 (resuming) and endpointUnregistered=1 */
    w = pp_latch_fail_register(2, 1, 0, g3, g3);
    assert(pp_latch_phase(w) == 2 /*still resuming*/);
    assert(pp_latch_unreg(w) == 1 /*STILL UNREGISTERED!*/);

    /* Subsequent resume MUST NOT return already_serving (0); must return register_only (2) */
    w = pp_latch_begin_resume(2, 1, 0, g3);
    assert(pp_latch_action(w) == 2 /*register_only*/);
    assert(pp_latch_phase(w) == 2 /*resuming*/);
    uint32_t g4 = pp_latch_gen(w);
    assert(g4 == 4);

    /* Stale commit from g3 rejected */
    uint64_t ws = pp_latch_commit_registered(2, 1, 0, g4, g3);
    assert(pp_latch_action(ws) == 0);
    assert(pp_latch_unreg(ws) == 1);

    /* Current commit succeeds */
    w = pp_latch_commit_registered(2, 1, 0, g4, g4);
    assert(pp_latch_action(w) == 1);
    assert(pp_latch_phase(w) == 0);
    assert(pp_latch_unreg(w) == 0);
    assert(pp_latch_gen(w) == 5);
}

static void test_boundary(void) {
    /* A6: Negative signed 32-bit values fail closed */
    assert(pp_boundary_allow_hop(0xFFFFFFFFu /* -1 */, 10) == 0);
    assert(pp_boundary_allow_hop(0x80000000u /* INT32_MIN */, 10) == 0);
    assert(pp_boundary_allow_hop(0, 10) == 1);
    assert(pp_boundary_allow_hop(9, 10) == 1);
    assert(pp_boundary_allow_hop(10, 10) == 0);
}

int main(void) {
    test_circuit_breaker();
    test_lease_table();
    test_banker_gate();
    test_elastic_controller();
    test_recovery_latch();
    test_boundary();
    printf("PASS: All 6 C99 native ProofPlane ABI test suites verified against libproofplane.so!\n");
    return 0;
}
