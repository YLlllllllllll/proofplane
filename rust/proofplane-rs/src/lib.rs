//! # proofplane-rs
//!
//! Safe, zero-allocation, `no_std`-compatible Rust bindings to **ProofPlane's**
//! 13.9 KB Lean 4.37.1 verified control-plane library (`libproofplane.so`).
//!
//! Designed for direct drop-in integration inside Rust-based LLM serving routers
//! and gateways (such as SGLang Router / NVIDIA Dynamo Rust Frontend / llm-d).
//! Every transition is mathematically proved in Lean 4 with bit-level C-ABI
//! refinement (`ProofPlane.Refinement`) and arbitrary-trace safety (`Star` closure).

#![cfg_attr(not(feature = "std"), no_std)]

pub mod ffi {
    extern "C" {
        pub fn pp_cb_allow(
            phase: u8,
            probe: u8,
            failures: u16,
            epoch: u32,
            open_until_ms: u64,
            now_ms: u64,
        ) -> u64;
        pub fn pp_cb_record_success(
            phase: u8,
            probe: u8,
            failures: u16,
            epoch: u32,
            msg_epoch: u32,
        ) -> u64;
        pub fn pp_cb_record_failure(
            phase: u8,
            probe: u8,
            is_fault: u8,
            failures: u16,
            max_failures: u16,
            epoch: u32,
            msg_epoch: u32,
        ) -> u64;

        pub fn pp_lease_acquire(phase: u8, in_flight: u16, cur_owner: u32, req_owner: u32) -> u64;
        pub fn pp_lease_start_dma(phase: u8, in_flight: u16, cur_owner: u32, caller: u32) -> u64;
        pub fn pp_lease_finish_dma(phase: u8, in_flight: u16, cur_owner: u32) -> u64;
        pub fn pp_lease_conclude(phase: u8, in_flight: u16, cur_owner: u32, caller: u32) -> u64;
        pub fn pp_lease_release(phase: u8, in_flight: u16, cur_owner: u32, caller: u32) -> u64;
        pub fn pp_lease_expire(
            phase: u8,
            in_flight: u16,
            cur_owner: u32,
            created_ms: u64,
            ttl_ms: u64,
            now_ms: u64,
        ) -> u64;

        pub fn pp_banker_decide(
            used_kv: u64,
            pending_kv: u64,
            need_kv: u64,
            safe_cap: u64,
            inflight: u32,
            max_slots: u32,
            scrape_ok: u8,
        ) -> u8;

        pub fn pp_elastic_step(
            n_p: u16,
            n_d: u16,
            d_floor: u16,
            p_floor: u16,
            draining: u16,
            d_kv_milli: u32,
            expand_max_milli: u32,
            reclaim_min_milli: u32,
            p_wait_ms: u64,
            p_trig_ms: u64,
            cooldown_until_ms: u64,
            now_ms: u64,
        ) -> u64;

        pub fn pp_latch_begin_pause(unreg: u8, gen: u32) -> u64;
        pub fn pp_latch_mark_unregistered(phase: u8, rej: u8, gen: u32) -> u64;
        pub fn pp_latch_begin_resume(phase: u8, unreg: u8, rej: u8, gen: u32) -> u64;
        pub fn pp_latch_commit_registered(
            phase: u8,
            unreg: u8,
            rej: u8,
            gen: u32,
            attempt_gen: u32,
        ) -> u64;
        pub fn pp_latch_fail_register(
            phase: u8,
            unreg: u8,
            rej: u8,
            gen: u32,
            attempt_gen: u32,
        ) -> u64;

        pub fn pp_boundary_allow_hop(raw_signed: u32, max_hops: u32) -> u8;
    }
}

/// Circuit breaker phase (Laws A2, A3, A6).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum CbPhase {
    Closed = 0,
    Open = 1,
    HalfOpen = 2,
}

impl CbPhase {
    #[inline]
    fn from_u8(v: u8) -> Self {
        match v & 3 {
            0 => Self::Closed,
            1 => Self::Open,
            _ => Self::HalfOpen,
        }
    }
}

/// Verified epoch-fenced CircuitBreaker (Laws A2 + A3 + A6).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct CircuitBreaker {
    pub phase: CbPhase,
    pub probe_in_flight: bool,
    pub failures: u16,
    pub epoch: u32,
    pub open_until_ms: u64,
    pub max_failures: u16,
    pub cooldown_ms: u64,
}

impl CircuitBreaker {
    #[inline]
    pub const fn new(max_failures: u16, cooldown_ms: u64) -> Self {
        Self {
            phase: CbPhase::Closed,
            probe_in_flight: false,
            failures: 0,
            epoch: 0,
            open_until_ms: 0,
            max_failures,
            cooldown_ms,
        }
    }

    /// Returns `(allowed, request_epoch)`.
    #[inline]
    pub fn allow(&mut self, now_ms: u64) -> (bool, u32) {
        let w = unsafe {
            ffi::pp_cb_allow(
                self.phase as u8,
                self.probe_in_flight as u8,
                self.failures,
                self.epoch,
                self.open_until_ms,
                now_ms,
            )
        };
        let dec = (w & 3) as u8;
        self.phase = CbPhase::from_u8(((w >> 2) & 3) as u8);
        self.probe_in_flight = ((w >> 4) & 1) != 0;
        if ((w >> 5) & 1) != 0 {
            self.open_until_ms = now_ms.saturating_add(self.cooldown_ms);
        }
        self.failures = ((w >> 16) & 0xFFFF) as u16;
        self.epoch = (w >> 32) as u32;
        (dec != 0, self.epoch)
    }

    #[inline]
    pub fn record_success(&mut self, msg_epoch: u32) {
        let w = unsafe {
            ffi::pp_cb_record_success(
                self.phase as u8,
                self.probe_in_flight as u8,
                self.failures,
                self.epoch,
                msg_epoch,
            )
        };
        self.phase = CbPhase::from_u8(((w >> 2) & 3) as u8);
        self.probe_in_flight = ((w >> 4) & 1) != 0;
        self.failures = ((w >> 16) & 0xFFFF) as u16;
        self.epoch = (w >> 32) as u32;
    }

    #[inline]
    pub fn record_failure(&mut self, msg_epoch: u32, is_server_fault: bool, now_ms: u64) {
        let w = unsafe {
            ffi::pp_cb_record_failure(
                self.phase as u8,
                self.probe_in_flight as u8,
                is_server_fault as u8,
                self.failures,
                self.max_failures,
                self.epoch,
                msg_epoch,
            )
        };
        self.phase = CbPhase::from_u8(((w >> 2) & 3) as u8);
        self.probe_in_flight = ((w >> 4) & 1) != 0;
        if ((w >> 5) & 1) != 0 {
            self.open_until_ms = now_ms.saturating_add(self.cooldown_ms);
        }
        self.failures = ((w >> 16) & 0xFFFF) as u16;
        self.epoch = (w >> 32) as u32;
    }
}

/// Verified BankerGate decision (Laws A1 + A3 + A6).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum BankerDecision {
    AdmitNormal = 0,
    AdmitEmptyBypass = 1,
    DenyScrape = 2,
    DenySlots = 3,
    DenyKv = 4,
}

#[inline]
pub fn banker_decide(
    used_kv: u64,
    pending_kv: u64,
    need_kv: u64,
    safe_cap: u64,
    inflight: u32,
    max_slots: u32,
    scrape_ok: bool,
) -> BankerDecision {
    let raw = unsafe {
        ffi::pp_banker_decide(
            used_kv,
            pending_kv,
            need_kv,
            safe_cap,
            inflight,
            max_slots,
            scrape_ok as u8,
        )
    };
    match raw {
        0 => BankerDecision::AdmitNormal,
        1 => BankerDecision::AdmitEmptyBypass,
        2 => BankerDecision::DenyScrape,
        3 => BankerDecision::DenySlots,
        _ => BankerDecision::DenyKv,
    }
}

/// Verified signed-hop fail-closed guard (Law A6).
#[inline]
pub fn allow_hop(raw_signed: i32, max_hops: u32) -> bool {
    unsafe { ffi::pp_boundary_allow_hop(raw_signed as u32, max_hops) != 0 }
}

/// Verified RecoveryLatch action (Law A4).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum ResumeAction {
    AlreadyServing = 0,
    ResumeEngineAndRegister = 1,
    RegisterOnly = 2,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct RecoveryLatch {
    pub phase: u8,
    pub endpoint_unregistered: bool,
    pub reject_new: bool,
    pub generation: u32,
}

impl RecoveryLatch {
    #[inline]
    pub const fn new() -> Self {
        Self {
            phase: 0,
            endpoint_unregistered: false,
            reject_new: false,
            generation: 0,
        }
    }

    #[inline]
    fn apply(&mut self, w: u64) -> u8 {
        self.phase = ((w >> 2) & 3) as u8;
        self.endpoint_unregistered = ((w >> 4) & 1) != 0;
        self.reject_new = ((w >> 5) & 1) != 0;
        self.generation = (w >> 32) as u32;
        (w & 3) as u8
    }

    #[inline]
    pub fn begin_pause(&mut self) {
        let w = unsafe { ffi::pp_latch_begin_pause(self.endpoint_unregistered as u8, self.generation) };
        self.apply(w);
    }

    #[inline]
    pub fn mark_unregistered(&mut self) {
        let w = unsafe { ffi::pp_latch_mark_unregistered(self.phase, self.reject_new as u8, self.generation) };
        self.apply(w);
    }

    #[inline]
    pub fn begin_resume(&mut self) -> (ResumeAction, u32) {
        let w = unsafe {
            ffi::pp_latch_begin_resume(
                self.phase,
                self.endpoint_unregistered as u8,
                self.reject_new as u8,
                self.generation,
            )
        };
        let act = match self.apply(w) {
            0 => ResumeAction::AlreadyServing,
            1 => ResumeAction::ResumeEngineAndRegister,
            _ => ResumeAction::RegisterOnly,
        };
        (act, self.generation)
    }

    #[inline]
    pub fn commit_registered(&mut self, attempt_gen: u32) -> bool {
        let w = unsafe {
            ffi::pp_latch_commit_registered(
                self.phase,
                self.endpoint_unregistered as u8,
                self.reject_new as u8,
                self.generation,
                attempt_gen,
            )
        };
        self.apply(w) != 0
    }

    #[inline]
    pub fn fail_register(&mut self, attempt_gen: u32) {
        let w = unsafe {
            ffi::pp_latch_fail_register(
                self.phase,
                self.endpoint_unregistered as u8,
                self.reject_new as u8,
                self.generation,
                attempt_gen,
            )
        };
        self.apply(w);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_breaker_laws_a2_a3_a6() {
        let mut cb = CircuitBreaker::new(2, 1_000);
        let (ok, ep0) = cb.allow(10);
        assert!(ok);
        // Client 4xx must never trip breaker (Law A6)
        cb.record_failure(ep0, false, 11);
        cb.record_failure(ep0, false, 12);
        assert_eq!(cb.phase, CbPhase::Closed);
        assert_eq!(cb.failures, 0);

        // Two server faults open breaker
        cb.record_failure(ep0, true, 13);
        cb.record_failure(ep0, true, 14);
        assert_eq!(cb.phase, CbPhase::Open);
        let open_ep = cb.epoch;

        // Open breaker immune to success (Law A2)
        cb.record_success(open_ep);
        assert_eq!(cb.phase, CbPhase::Open);

        // Single-probe exclusivity after cooldown (Law A3)
        let (probe_ok, probe_ep) = cb.allow(2_000);
        assert!(probe_ok);
        assert_eq!(cb.phase, CbPhase::HalfOpen);
        let (second_ok, _) = cb.allow(2_001);
        assert!(!second_ok);

        cb.record_success(probe_ep);
        assert_eq!(cb.phase, CbPhase::Closed);
    }

    #[test]
    fn test_banker_overflow_free_and_empty_bypass() {
        assert_eq!(
            banker_decide(u64::MAX - 5, 10, 1, u64::MAX, 1, 64, true),
            BankerDecision::DenyKv
        );
        assert_eq!(
            banker_decide(0, 0, 999_999, 1_000, 0, 64, true),
            BankerDecision::AdmitEmptyBypass
        );
        assert_eq!(
            banker_decide(0, 0, 100, 1_000, 0, 64, false),
            BankerDecision::DenyScrape
        );
    }

    #[test]
    fn test_latch_and_negative_hop() {
        let mut l = RecoveryLatch::new();
        l.begin_pause();
        l.mark_unregistered();
        let (act1, g1) = l.begin_resume();
        assert_eq!(act1, ResumeAction::ResumeEngineAndRegister);
        l.fail_register(g1);
        assert!(l.endpoint_unregistered);
        let (act2, g2) = l.begin_resume();
        assert_eq!(act2, ResumeAction::RegisterOnly);
        assert!(l.commit_registered(g2));
        assert!(!l.endpoint_unregistered);
        assert!(!allow_hop(-1, 5));
        assert!(allow_hop(4, 5));
    }
}
