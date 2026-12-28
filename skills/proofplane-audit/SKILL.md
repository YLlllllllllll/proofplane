---
name: proofplane-audit
description: Neuro-symbolic formal auditor for distributed LLM serving & cloud control planes using ProofPlane's Six Universal Laws (A1–A6) in Lean 4. Extracts suspect state machines, verifies counterexamples, enforces Intent-Guard checks against existing upstream unit tests, synthesizes deterministic failing-before-fix reproducers, and recommends minimal fixes or drop-in ProofPlane verified shields.
---

# ProofPlane Audit Skill — Six-Law Neuro-Symbolic Control-Plane Auditor

Use this skill when auditing any distributed inference engine (e.g., `vLLM`, `SGLang`, `Dynamo`, `LMCache`, `TRT-LLM`, `Mooncake`, `llm-d`), router, autoscaler, or KV-transfer connector for P0/P1 liveness, memory-safety, concurrency, or isolation bugs.

## The Six Universal Laws (A1–A6)

Every audit scans code strictly against these six orthogonal invariants rather than ad-hoc bug checklists:

| Law | Mathematical Invariant | Primary Bug Patterns Caught |
|---|---|---|
| **A1 · Affine Resource Conservation & Ownership** | Unique linear owner; `in_flight > 0` blocks physical free; every abort/timeout/exception path reaches `Released`; non-owner cannot mutate/steal owner state. | Remote RDMA Write-After-Free on timeout, GPU KV block / slot leaks on client abort, refcount underflow, plain-dict lock eviction with queued waiters. |
| **A2 · Monotone Epoch / Incarnation Separation** | Every async callback, health probe, RDMA session, or retry carries monotone `epoch`; `msg.epoch < cur.epoch` is a strict no-op; restarts increment incarnation. | Pre-outage async completions closing an `OPEN` circuit breaker, stale RDMA peer sessions after restart, write-once failure latches locking restarted workers forever. |
| **A3 · Bounded Liveness & Progress** | Every wait/retry/open-breaker has a finite bound and decreasing `Nat` ranking function; empty healthy cluster must make progress (`emptyBypass`); non-faults never trip infrastructure breakers. | `timeout=None` hangs, unbounded retry loops, circuit breakers without cooldown/half-open recovery, empty-cluster deadlock on oversized prompts, PP/TP rank hangs. |
| **A4 · Atomic Commit-Before-Release** | Recovery latches, drain fences, and membership guards never clear until their external side-effect (service registration, DMA drain, consensus) has durably committed. | Pause/wake/drain clearing flags before `register_endpoint_instance()` succeeds, decrementing inflight before KV transfer completes, swapping leases pre-validation. |
| **A5 · Lyapunov Hysteresis & Floor Conservation** | Expand and reclaim thresholds have strict deadband (`expandMax < reclaimMin`); hard safety floors (`dFloor`, `pFloor`) hold unconditionally; live config updates recompute latches. | P↔D role oscillation, crossing decode safety floors, stale overload latches on live threshold update, dropped per-rank load counters on worker inheritance. |
| **A6 · Total Boundary Refinement & Adversarial Isolation** | All FFI/HTTP/gRPC/ZMQ/multi-rank boundaries fail closed on `NaN`/`Inf`/negative/overflow/`[]→None`; ambiguous cross-node room collisions fail closed under adversarial reordering. | Negative hop-header bypass, `NaN` crash at FFI boundary, `[]` stripped to `None` bypassing wire validation, opposite-order duplicate room cross-tenant KV leak, 4xx tripping breaker. |

## Mandatory 5-Stage Verification Pipeline (Zero-Hallucination Gate)

1. **Law-Guided Code Slicing**:
   - Locate state-machine files (KV connectors, RDMA transfer threads, circuit breakers, admission gates, autoscalers, pause/resume/drain handlers, lock/lease tables).
   - Map each suspect state transition to one of `A1–A6` with exact `file:line` citations.
2. **Intent-Guard Check (Anti-False-Positive Gate)**:
   - Before declaring a finding a bug, inspect existing unit tests and `git log -S` around the suspect lines!
   - If upstream tests explicitly codify that behavior as an intentional contract (e.g., infinite heartbeat retry across router outages or opening admission before registration reply), **DISCARD** the finding immediately.
3. **Adversarial Dual-Node & Counterexample Check**:
   - Model the transition under ProofPlane's Lean 4 laws (including adversarial network reordering/duplication/restart from `ProofPlane.Network`).
   - Confirm a concrete finite trace violates the law — AND confirm the proposed fix does NOT introduce a secondary violation (e.g., opposite-order cross-pairing under `A6`).
4. **Executable Reproducer-First Verification**:
   - Write a minimal, deterministic CPU-only unit test that **FAILS** on unmodified code and **PASSES** after the minimal surgical fix.
   - Run all existing sibling unit tests and repository linters (`ruff`, `mypy`, `pre-commit`, DCO check).
5. **Runtime Shield Recommendation**:
   - Where applicable, recommend replacing hand-rolled control-plane state machines with ProofPlane's zero-dependency Lean-4-compiled native primitives (`VerifiedCircuitBreaker`, `VerifiedLeaseTable`, `VerifiedBankerGate`, `VerifiedElasticController`, `VerifiedRecoveryLatch`).
