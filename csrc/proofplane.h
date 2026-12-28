/*
 * ProofPlane v5.0 — Zero-Dependency C99 / Rust / Go FFI Header
 *
 * Every pp_* symbol below is compiled directly from Lean 4.37.1 verified C-IR
 * (ProofPlane.ExportABI) with 0 sorryAx, 0 custom axioms, and 0 runtime
 * dependency on libleanshared.so.
 *
 * Apache-2.0 License
 */
#ifndef PROOFPLANE_H
#define PROOFPLANE_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* 1. CircuitBreaker (Laws A2 + A3 + A6) */
/* Packed uint64_t layout:
 *   bits  0..1 : decision (0=denied/noop, 1=allowed/applied, 2=probe_admitted)
 *   bits  2..3 : new_phase (0=closed, 1=open, 2=half_open)
 *   bit   4    : new_probe_in_flight (0/1)
 *   bit   5    : arm_cooldown (1 => open_until_ms = now_ms + cooldown_ms)
 *   bits 16..31: new_failures (uint16_t, saturating)
 *   bits 32..63: new_epoch (uint32_t)
 */
uint64_t pp_cb_allow(uint8_t phase, uint8_t probe, uint16_t failures,
                     uint32_t epoch, uint64_t open_until_ms, uint64_t now_ms);
uint64_t pp_cb_record_success(uint8_t phase, uint8_t probe, uint16_t failures,
                              uint32_t epoch, uint32_t msg_epoch);
uint64_t pp_cb_record_failure(uint8_t phase, uint8_t probe, uint8_t is_fault,
                              uint16_t failures, uint16_t max_failures,
                              uint32_t epoch, uint32_t msg_epoch);

static inline uint8_t  pp_cb_decision(uint64_t w) { return (uint8_t)(w & 3ULL); }
static inline uint8_t  pp_cb_phase(uint64_t w)    { return (uint8_t)((w >> 2) & 3ULL); }
static inline uint8_t  pp_cb_probe(uint64_t w)    { return (uint8_t)((w >> 4) & 1ULL); }
static inline uint8_t  pp_cb_arm_cd(uint64_t w)   { return (uint8_t)((w >> 5) & 1ULL); }
static inline uint16_t pp_cb_failures(uint64_t w) { return (uint16_t)((w >> 16) & 0xFFFFULL); }
static inline uint32_t pp_cb_epoch(uint64_t w)    { return (uint32_t)((w >> 32) & 0xFFFFFFFFULL); }

/* 2. LeaseTable (Laws A1 + A4 + A6) */
/* Packed uint64_t layout:
 *   bit   0    : flag (granted / ok / can_free_now)
 *   bit   1    : poisoned_existing (1 on in-flight duplicate collision)
 *   bits  2..4 : new_phase (0=free, 1=active, 2=draining, 3=failed, 4=concluded)
 *   bits 16..31: new_in_flight_dma (uint16_t)
 *   bits 32..63: new_owner_id (uint32_t)
 */
uint64_t pp_lease_acquire(uint8_t phase, uint16_t in_flight,
                          uint32_t cur_owner, uint32_t req_owner);
uint64_t pp_lease_start_dma(uint8_t phase, uint16_t in_flight,
                            uint32_t cur_owner, uint32_t caller);
uint64_t pp_lease_finish_dma(uint8_t phase, uint16_t in_flight,
                             uint32_t cur_owner);
uint64_t pp_lease_conclude(uint8_t phase, uint16_t in_flight,
                           uint32_t cur_owner, uint32_t caller);
uint64_t pp_lease_release(uint8_t phase, uint16_t in_flight,
                          uint32_t cur_owner, uint32_t caller);
uint64_t pp_lease_expire(uint8_t phase, uint16_t in_flight, uint32_t cur_owner,
                         uint64_t created_ms, uint64_t ttl_ms, uint64_t now_ms);

static inline uint8_t  pp_lease_flag(uint64_t w)      { return (uint8_t)(w & 1ULL); }
static inline uint8_t  pp_lease_poisoned(uint64_t w)  { return (uint8_t)((w >> 1) & 1ULL); }
static inline uint8_t  pp_lease_phase(uint64_t w)     { return (uint8_t)((w >> 2) & 7ULL); }
static inline uint16_t pp_lease_inflight(uint64_t w)  { return (uint16_t)((w >> 16) & 0xFFFFULL); }
static inline uint32_t pp_lease_owner(uint64_t w)     { return (uint32_t)((w >> 32) & 0xFFFFFFFFULL); }

/* 3. BankerGate (Laws A1 + A3 + A6) */
/* Returns: 0=admit_normal, 1=admit_empty_bypass, 2=deny_scrape, 3=deny_slots, 4=deny_kv */
uint8_t pp_banker_decide(uint64_t used_kv, uint64_t pending_kv,
                         uint64_t need_kv, uint64_t safe_cap,
                         uint32_t inflight, uint32_t max_slots,
                         uint8_t scrape_ok);

/* 4. ElasticController (Laws A5 + A4 + A1) */
/* Packed uint64_t layout:
 *   bits  0..1 : action (0=hold, 1=expand_p, 2=reclaim_d)
 *   bit   2    : arm_cooldown (0/1)
 *   bits 16..31: new_n_prefill (uint16_t)
 *   bits 32..47: new_n_decode (uint16_t)
 */
uint64_t pp_elastic_step(uint16_t n_p, uint16_t n_d, uint16_t d_floor,
                         uint16_t p_floor, uint16_t draining,
                         uint32_t d_kv_milli, uint32_t expand_max_milli,
                         uint32_t reclaim_min_milli, uint64_t p_wait_ms,
                         uint64_t p_trig_ms, uint64_t cooldown_until_ms,
                         uint64_t now_ms);

static inline uint8_t  pp_elastic_action(uint64_t w) { return (uint8_t)(w & 3ULL); }
static inline uint8_t  pp_elastic_arm_cd(uint64_t w) { return (uint8_t)((w >> 2) & 1ULL); }
static inline uint16_t pp_elastic_np(uint64_t w)     { return (uint16_t)((w >> 16) & 0xFFFFULL); }
static inline uint16_t pp_elastic_nd(uint64_t w)     { return (uint16_t)((w >> 32) & 0xFFFFULL); }

/* 5. RecoveryLatch (Laws A4 + A2 + A3) */
/* Packed uint64_t layout:
 *   bits  0..1 : action (0=already_serving/noop, 1=resume_engine_and_register/committed, 2=register_only)
 *   bits  2..3 : new_phase (0=serving, 1=paused, 2=resuming)
 *   bit   4    : new_endpoint_unregistered (0/1)
 *   bit   5    : new_reject_new (0/1)
 *   bits 32..63: new_generation (uint32_t)
 */
uint64_t pp_latch_begin_pause(uint8_t unreg, uint32_t gen);
uint64_t pp_latch_mark_unregistered(uint8_t phase, uint8_t rej, uint32_t gen);
uint64_t pp_latch_begin_resume(uint8_t phase, uint8_t unreg, uint8_t rej, uint32_t gen);
uint64_t pp_latch_commit_registered(uint8_t phase, uint8_t unreg, uint8_t rej,
                                    uint32_t gen, uint32_t attempt_gen);
uint64_t pp_latch_fail_register(uint8_t phase, uint8_t unreg, uint8_t rej,
                                uint32_t gen, uint32_t attempt_gen);

static inline uint8_t  pp_latch_action(uint64_t w) { return (uint8_t)(w & 3ULL); }
static inline uint8_t  pp_latch_phase(uint64_t w)  { return (uint8_t)((w >> 2) & 3ULL); }
static inline uint8_t  pp_latch_unreg(uint64_t w)  { return (uint8_t)((w >> 4) & 1ULL); }
static inline uint8_t  pp_latch_rej(uint64_t w)    { return (uint8_t)((w >> 5) & 1ULL); }
static inline uint32_t pp_latch_gen(uint64_t w)    { return (uint32_t)((w >> 32) & 0xFFFFFFFFULL); }

/* 6. Total Boundary Helpers (Law A6) */
uint8_t pp_boundary_allow_hop(uint32_t raw_signed, uint32_t max_hops);

#ifdef __cplusplus
}
#endif

#endif /* PROOFPLANE_H */
