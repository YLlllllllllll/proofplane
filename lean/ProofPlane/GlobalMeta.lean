import ProofPlane.Laws
import ProofPlane.Network
import ProofPlane.Automata.CircuitBreaker
import ProofPlane.Automata.LeaseTable
import ProofPlane.Automata.BankerGate
import ProofPlane.Automata.ElasticController
import ProofPlane.Automata.RecoveryLatch

/-!
# ProofPlane.GlobalMeta — Compositional Cross-Automaton Meta-Theorems (M1, M2, M3)

Proves that composing the 5 verified automata together preserves system-wide safety and
liveness without cross-controller interference or contradiction:
- **M1 (`Admission × CircuitBreaker`)**: An empty healthy cluster is NEVER deadlocked by
  `BankerGate` and NEVER self-tripped by client 4xx/cancel errors in `CircuitBreaker`.
- **M2 (`ElasticController × RecoveryLatch`)**: Coupled elastic scaling + worker pause/resume
  preserves `nDecode ≥ dFloor`, conserves `nPrefill + nDecode`, blocks `expandP` during
  drains, and keeps unregistered workers retryable until `register_endpoint_instance` commits.
- **M3 (`LeaseTable × Adversarial DualNodeNet`)**: Combining affine DMA pinning with
  fail-closed in-flight collision rules out BOTH remote RDMA Write-After-Free AND
  opposite-order cross-request KV/token leakage simultaneously.
-/

namespace ProofPlane.GlobalMeta

open ProofPlane.Automata

/-- **GlobalMeta M1 (Joint Admission Liveness & Non-Fault Breaker Immunity)**:
    Given an empty healthy cluster (`BankerGate`) behind a closed `CircuitBreaker`,
    a burst of client 4xx / disconnect errors (`isFault = false`) keeps the breaker
    closed AND `BankerGate` immediately admits the next request (even oversized). -/
theorem M1_admission_and_breaker_joint_liveness
    (cfg : CircuitBreaker.Config)
    (cb : CircuitBreaker.State)
    (inp : BankerGate.Input)
    (hClosed : cb.phase = .closed)
    (hOk : inp.scrapeOk = true)
    (hCap : inp.safeCap > 0)
    (hSlots : inp.maxSlots > 0)
    (hEmpty : inp.usedKv = 0 ∧ inp.pendingKv = 0 ∧ inp.inflight = 0)
    (msgEpoch nowMs : Nat) :
    let cb' := CircuitBreaker.recordFailure cfg cb msgEpoch false nowMs
    (CircuitBreaker.allow cfg cb' nowMs).1 = true ∧
    (BankerGate.decide inp).isAdmit = true := by
  have hCb : CircuitBreaker.recordFailure cfg cb msgEpoch false nowMs = cb :=
    CircuitBreaker.non_fault_never_mutates cfg cb msgEpoch nowMs
  have hAllow : (CircuitBreaker.allow cfg cb nowMs).1 = true := by
    simp [CircuitBreaker.allow, hClosed]
  have hAdmit := (BankerGate.empty_cluster_always_progresses inp hOk hCap hSlots hEmpty).2
  exact ⟨by simpa [hCb] using hAllow, hAdmit⟩

/-- **GlobalMeta M2 (Coupled Elastic Scaling × Recovery Latch Safety)**:
    When a worker is undergoing pause/drain/re-registration (`draining > 0` and
    `endpointUnregistered = true`), the coupled system simultaneously guarantees:
    1. `ElasticController` refuses `expandP` (cannot borrow/switch roles mid-drain);
    2. `ElasticController` preserves `nDecode ≥ dFloor` and `nPrefill + nDecode`;
    3. `RecoveryLatch` refuses false early-return `"already serving"` until registration commits! -/
theorem M2_elastic_and_recovery_joint_safety
    (p : ElasticController.Params)
    (cs : ElasticController.ClusterState)
    (tel : ElasticController.Telemetry)
    (cd : Nat)
    (rl : RecoveryLatch.State)
    (hFloor : cs.nDecode ≥ p.dFloor)
    (hDraining : cs.draining > 0)
    (hUnreg : rl.endpointUnregistered = true) :
    (ElasticController.step p cs tel cd).1 ≠ .expandP ∧
    (ElasticController.step p cs tel cd).2.nDecode ≥ p.dFloor ∧
    (ElasticController.step p cs tel cd).2.nPrefill + (ElasticController.step p cs tel cd).2.nDecode =
      cs.nPrefill + cs.nDecode ∧
    (RecoveryLatch.beginResume rl).1 ≠ .alreadyServing := by
  exact ⟨
    ElasticController.drain_blocks_expandP p cs tel cd hDraining,
    ElasticController.d_floor_preserved p cs tel cd hFloor,
    ElasticController.total_workers_conserved p cs tel cd,
    RecoveryLatch.never_early_return_while_unregistered rl (Or.inl hUnreg)
  ⟩

/-- **GlobalMeta M3 (Joint RDMA Memory Safety × Adversarial Cross-Node Isolation)**:
    Under `LeaseTable` + `CollisionPolicy.failClosed`:
    1. Any in-flight DMA buffer (`inFlightDma > 0`) cannot be freed on premature release or TTL timeout;
    2. Any duplicate arrival on an active room fails closed on the colliding node AND
       prevents cross-request KV/token pairing across ALL adversarial P/D network reorderings. -/
theorem M3_rdma_safety_and_cross_node_isolation
    (e : LeaseTable.LeaseEntry) (caller reqOwner nowMs ttlMs : Nat)
    (tr : List ProofPlane.Network.NetEvent)
    (hAct : e.phase = .active)
    (hDma : e.inFlightDma > 0)
    (hDupP : ProofPlane.Network.countArriveP tr ≥ 2) :
    (LeaseTable.release e caller).1 = false ∧
    (LeaseTable.expireSweep e nowMs).1 = false ∧
    (LeaseTable.acquire e reqOwner nowMs ttlMs).2.2.phase = .failed ∧
    ¬ ProofPlane.Network.crossRequestLeak
        (ProofPlane.Network.netRun .failClosed { prefill := .empty, decode := .empty } tr) := by
  have hNonFree : e.phase ≠ .free := by simp [hAct]
  have hNoFree := LeaseTable.no_free_while_dma_inflight e caller nowMs hNonFree hDma
  have hDup := LeaseTable.duplicate_inflight_fails_closed e reqOwner nowMs ttlMs hAct
  have hIso := ProofPlane.Network.fail_closed_prevents_cross_pairing tr hDupP
  exact ⟨hNoFree.1, hNoFree.2.2.1, hDup.2.2.1, hIso⟩

end ProofPlane.GlobalMeta
