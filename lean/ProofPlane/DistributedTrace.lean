import ProofPlane.Laws
import ProofPlane.Network
import ProofPlane.Automata.CircuitBreaker
import ProofPlane.Automata.LeaseTable
import ProofPlane.Automata.BankerGate
import ProofPlane.Automata.ElasticController
import ProofPlane.Automata.RecoveryLatch

/-!
# ProofPlane.DistributedTrace — Arbitrary-Length Multi-Subsystem Cluster Safety (`Star` Closure)

Models the **coupled distributed serving control plane** composing ALL FIVE verified automata
plus the adversarial dual-node network under **arbitrary finite interleavings (`Star` closure,
any trace length $N \ge 0$)** of asynchronous events:
- CircuitBreaker (`allow`, `recordSuccess`, `recordFault`, `recordClient4xx`)
- LeaseTable (`acquire`, `startDma`, `finishDma`, `conclude`, `release`, `expireSweep`)
- ElasticController (`elasticStep` with live telemetry & drains)
- RecoveryLatch (`beginPause`, `markUnregistered`, `beginResume`, `commitRegistered`, `failRegister`)
- Dual-Node Adversarial Network (`netArriveP`, `netArriveD`, `netDrop`)

Proves inductively over ALL finite traces (`Star clusterLTS w0 tr w1`):
1. **`distributed_cluster_star_safety`**: Joint 6-component global safety invariant holds at
   every reachable state after ANY number of concurrent interleaved steps!
2. **`distributed_cluster_star_epoch_monotone`**: CircuitBreaker epoch and RecoveryLatch
   generation never regress across arbitrary traces!
3. **`distributed_cluster_client4xx_burst_invariant`**: An arbitrary finite burst of client
   4xx / disconnect errors leaves the entire coupled cluster world bit-for-bit identical!
-/

namespace ProofPlane.DistributedTrace

open ProofPlane
open ProofPlane.Automata

structure ClusterConfig where
  cbCfg : CircuitBreaker.Config
  elParams : ElasticController.Params
  elCooldownMs : Nat
  totalWorkers : Nat

structure ClusterWorld where
  breaker : CircuitBreaker.State
  lease : LeaseTable.LeaseEntry
  elastic : ElasticController.ClusterState
  latch : RecoveryLatch.State
  net : Network.DualRoomState
  deriving DecidableEq, Repr

/-- Unified asynchronous event vocabulary covering all 5 subsystems + adversarial network. -/
inductive ClusterEvent where
  | cbAllow (nowMs : Nat)
  | cbSuccess (msgEpoch : Nat)
  | cbFault (msgEpoch nowMs : Nat)
  | cbClient4xx (msgEpoch nowMs : Nat)
  | leaseAcquire (reqOwner nowMs ttlMs : Nat)
  | leaseStartDma (caller : Nat)
  | leaseFinishDma
  | leaseConclude (caller : Nat)
  | leaseRelease (caller : Nat)
  | leaseExpire (nowMs : Nat)
  | elasticStep (tel : ElasticController.Telemetry)
  | latchPause
  | latchMarkUnreg
  | latchResume
  | latchCommitReg (attemptGen : Nat)
  | latchFailReg (attemptGen : Nat)
  | netEvent (ev : Network.NetEvent)
  deriving DecidableEq, Repr

def clusterStepFn (cfg : ClusterConfig) (w : ClusterWorld) : ClusterEvent → ClusterWorld
  | .cbAllow nowMs =>
    { w with breaker := (CircuitBreaker.allow cfg.cbCfg w.breaker nowMs).2.1 }
  | .cbSuccess ep =>
    { w with breaker := CircuitBreaker.recordSuccess w.breaker ep }
  | .cbFault ep nowMs =>
    { w with breaker := CircuitBreaker.recordFailure cfg.cbCfg w.breaker ep true nowMs }
  | .cbClient4xx ep nowMs =>
    { w with breaker := CircuitBreaker.recordFailure cfg.cbCfg w.breaker ep false nowMs }
  | .leaseAcquire owner nowMs ttlMs =>
    { w with lease := (LeaseTable.acquire w.lease owner nowMs ttlMs).2.2 }
  | .leaseStartDma caller =>
    { w with lease := (LeaseTable.startDma w.lease caller).2 }
  | .leaseFinishDma =>
    { w with lease := (LeaseTable.finishDma w.lease).2 }
  | .leaseConclude caller =>
    { w with lease := (LeaseTable.conclude w.lease caller).2 }
  | .leaseRelease caller =>
    { w with lease := (LeaseTable.release w.lease caller).2 }
  | .leaseExpire nowMs =>
    { w with lease := (LeaseTable.expireSweep w.lease nowMs).2 }
  | .elasticStep tel =>
    { w with elastic := (ElasticController.step cfg.elParams w.elastic tel cfg.elCooldownMs).2 }
  | .latchPause =>
    { w with latch := RecoveryLatch.beginPause w.latch }
  | .latchMarkUnreg =>
    { w with latch := RecoveryLatch.markUnregistered w.latch }
  | .latchResume =>
    { w with latch := (RecoveryLatch.beginResume w.latch).2.1 }
  | .latchCommitReg g =>
    { w with latch := RecoveryLatch.commitRegistered w.latch g }
  | .latchFailReg g =>
    { w with latch := RecoveryLatch.failRegister w.latch g }
  | .netEvent nev =>
    { w with net := Network.netStep .failClosed w.net nev }

/-- Joint global safety invariant across ALL coupled subsystems simultaneously. -/
def ClusterSafe (cfg : ClusterConfig) (w : ClusterWorld) : Prop :=
  -- (I1) Law A5: Hard decode safety floor
  w.elastic.nDecode ≥ cfg.elParams.dFloor ∧
  -- (I2) Law A5: Hard prefill safety floor
  w.elastic.nPrefill ≥ cfg.elParams.pFloor ∧
  -- (I3) Law A1: Strict worker conservation
  w.elastic.nPrefill + w.elastic.nDecode = cfg.totalWorkers ∧
  -- (I4) Law A1: Zero RDMA Write-After-Free (never free while DMA in-flight)
  (w.lease.phase = .free → w.lease.inFlightDma = 0) ∧
  -- (I5) Law A2/A3: Open circuit breaker never has probeInFlight = true
  (w.breaker.phase = .open_ → w.breaker.probeInFlight = false) ∧
  -- (I6) Law A4: Unregistered or rejecting worker never triggers false alreadyServing
  ((w.latch.endpointUnregistered = true ∨ w.latch.rejectNew = true) →
    (RecoveryLatch.beginResume w.latch).1 ≠ .alreadyServing)

/-- Deterministic cluster LTS over `ClusterWorld` and `ClusterEvent`. -/
def clusterLTS (cfg : ClusterConfig) : LTS ClusterWorld ClusterEvent where
  init w := ClusterSafe cfg w
  step w e w' := w' = clusterStepFn cfg w e

/-- Single-step preservation lemma for all 17 asynchronous cluster events. -/
theorem clusterStep_preserves_safe (cfg : ClusterConfig) (w : ClusterWorld) (e : ClusterEvent)
    (hSafe : ClusterSafe cfg w) :
    ClusterSafe cfg (clusterStepFn cfg w e) := by
  obtain ⟨hD, hP, hTot, hDma, hCb, hLat⟩ := hSafe
  have hLatAll : ∀ l : RecoveryLatch.State,
      (l.endpointUnregistered = true ∨ l.rejectNew = true) →
      (RecoveryLatch.beginResume l).1 ≠ .alreadyServing :=
    fun l h => RecoveryLatch.never_early_return_while_unregistered l h
  cases e with
  | cbAllow nowMs =>
    refine ⟨hD, hP, hTot, hDma, ?_, hLat⟩
    simp only [clusterStepFn]
    unfold CircuitBreaker.allow
    cases hPh : w.breaker.phase with
    | closed => simp [hPh]
    | open_ =>
      dsimp only
      split
      · intro _; exact hCb hPh
      · simp
    | halfOpen =>
      dsimp only
      split <;> simp [hPh]
  | cbSuccess ep =>
    refine ⟨hD, hP, hTot, hDma, ?_, hLat⟩
    simp only [clusterStepFn]
    unfold CircuitBreaker.recordSuccess
    split
    · exact hCb
    · cases hPh : w.breaker.phase with
      | closed => simp
      | open_ => simp [hPh]; exact hCb hPh
      | halfOpen => simp
  | cbFault ep nowMs =>
    refine ⟨hD, hP, hTot, hDma, ?_, hLat⟩
    simp only [clusterStepFn]
    unfold CircuitBreaker.recordFailure
    split
    · exact hCb
    · cases hPh : w.breaker.phase with
      | closed => dsimp only; split <;> simp
      | open_ => simp
      | halfOpen => simp
  | cbClient4xx ep nowMs =>
    have hEq := CircuitBreaker.non_fault_never_mutates cfg.cbCfg w.breaker ep nowMs
    refine ⟨hD, hP, hTot, hDma, ?_, hLat⟩
    simpa [clusterStepFn, hEq] using hCb
  | leaseAcquire owner nowMs ttlMs =>
    refine ⟨hD, hP, hTot, ?_, hCb, hLat⟩
    simp only [clusterStepFn]
    unfold LeaseTable.acquire
    cases hPh : w.lease.phase <;> simp [hPh]
  | leaseStartDma caller =>
    refine ⟨hD, hP, hTot, ?_, hCb, hLat⟩
    simp only [clusterStepFn]
    unfold LeaseTable.startDma
    split <;> simp_all
  | leaseFinishDma =>
    refine ⟨hD, hP, hTot, ?_, hCb, hLat⟩
    simp only [clusterStepFn]
    unfold LeaseTable.finishDma
    split
    · exact hDma
    · dsimp only
      split
      · simp [LeaseTable.emptyEntry]
      · intro hFree; have h0 := hDma hFree; simp [h0]
  | leaseConclude caller =>
    refine ⟨hD, hP, hTot, ?_, hCb, hLat⟩
    simp only [clusterStepFn]
    unfold LeaseTable.conclude
    split <;> simp_all
  | leaseRelease caller =>
    refine ⟨hD, hP, hTot, ?_, hCb, hLat⟩
    simp only [clusterStepFn]
    unfold LeaseTable.release
    split
    · exact hDma
    · split
      · exact hDma
      · split
        · simp
        · simp [LeaseTable.emptyEntry]
  | leaseExpire nowMs =>
    refine ⟨hD, hP, hTot, ?_, hCb, hLat⟩
    simp only [clusterStepFn]
    unfold LeaseTable.expireSweep
    split
    · exact hDma
    · split
      · simp
      · simp [LeaseTable.emptyEntry]
  | elasticStep tel =>
    refine ⟨
      ElasticController.d_floor_preserved cfg.elParams w.elastic tel cfg.elCooldownMs hD,
      ElasticController.p_floor_preserved cfg.elParams w.elastic tel cfg.elCooldownMs hP,
      by simp only [clusterStepFn]; rw [ElasticController.total_workers_conserved]; exact hTot,
      hDma, hCb, hLat
    ⟩
  | latchPause => exact ⟨hD, hP, hTot, hDma, hCb, hLatAll _⟩
  | latchMarkUnreg => exact ⟨hD, hP, hTot, hDma, hCb, hLatAll _⟩
  | latchResume => exact ⟨hD, hP, hTot, hDma, hCb, hLatAll _⟩
  | latchCommitReg g => exact ⟨hD, hP, hTot, hDma, hCb, hLatAll _⟩
  | latchFailReg g => exact ⟨hD, hP, hTot, hDma, hCb, hLatAll _⟩
  | netEvent nev => exact ⟨hD, hP, hTot, hDma, hCb, hLat⟩

/-- **Flagship Arbitrary-Trace Theorem 1 (Inductive Multi-Subsystem Safety Over `Star`)**:
    Starting from ANY safe cluster state `w0`, across ANY finite trace `tr` of arbitrary
    length and arbitrary asynchronous interleaving of all 17 event types, `ClusterSafe`
    holds unconditionally at the final state `w1`! -/
theorem distributed_cluster_star_safety (cfg : ClusterConfig)
    {w0 w1 : ClusterWorld} {tr : List ClusterEvent}
    (hInit : ClusterSafe cfg w0)
    (hTrace : Star (clusterLTS cfg) w0 tr w1) :
    ClusterSafe cfg w1 := by
  apply star_preserves_invariant (clusterLTS cfg) (ClusterSafe cfg) _ hInit hTrace
  intro s e s' hS hStep
  rw [hStep]
  exact clusterStep_preserves_safe cfg s e hS

/-- Single-step monotonicity of BOTH CircuitBreaker epoch and RecoveryLatch generation. -/
theorem clusterStep_epoch_monotone (cfg : ClusterConfig) (w : ClusterWorld) (e : ClusterEvent) :
    w.breaker.epoch ≤ (clusterStepFn cfg w e).breaker.epoch ∧
    w.latch.generation ≤ (clusterStepFn cfg w e).latch.generation := by
  cases e with
  | cbAllow nowMs =>
    exact ⟨(CircuitBreaker.epoch_monotone_all cfg.cbCfg w.breaker 0 nowMs true).1, Nat.le_refl _⟩
  | cbSuccess ep =>
    exact ⟨(CircuitBreaker.epoch_monotone_all cfg.cbCfg w.breaker ep 0 true).2.1, Nat.le_refl _⟩
  | cbFault ep nowMs =>
    exact ⟨(CircuitBreaker.epoch_monotone_all cfg.cbCfg w.breaker ep nowMs true).2.2, Nat.le_refl _⟩
  | cbClient4xx ep nowMs =>
    exact ⟨(CircuitBreaker.epoch_monotone_all cfg.cbCfg w.breaker ep nowMs false).2.2, Nat.le_refl _⟩
  | latchPause =>
    exact ⟨Nat.le_refl _, by simp [clusterStepFn, RecoveryLatch.beginPause]⟩
  | latchMarkUnreg =>
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | latchResume =>
    refine ⟨Nat.le_refl _, ?_⟩
    simp only [clusterStepFn]
    unfold RecoveryLatch.beginResume
    split <;> simp
  | latchCommitReg g =>
    refine ⟨Nat.le_refl _, ?_⟩
    simp only [clusterStepFn]
    unfold RecoveryLatch.commitRegistered
    split
    · exact Nat.le_refl _
    · split <;> simp
  | latchFailReg g =>
    refine ⟨Nat.le_refl _, ?_⟩
    simp only [clusterStepFn]
    unfold RecoveryLatch.failRegister
    split <;> simp
  | _ => exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- **Flagship Arbitrary-Trace Theorem 2 (Global Monotone Epoch & Generation Over `Star`)**: -/
theorem distributed_cluster_star_epoch_monotone (cfg : ClusterConfig)
    {w0 w1 : ClusterWorld} {tr : List ClusterEvent}
    (hTrace : Star (clusterLTS cfg) w0 tr w1) :
    w0.breaker.epoch ≤ w1.breaker.epoch ∧ w0.latch.generation ≤ w1.latch.generation := by
  induction hTrace with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @tail s2 s3 tr0 ev _ hStep ih =>
    rw [hStep]
    have hM := clusterStep_epoch_monotone cfg s2 ev
    exact ⟨Nat.le_trans ih.1 hM.1, Nat.le_trans ih.2 hM.2⟩

/-- **Flagship Arbitrary-Trace Theorem 3 (Client 4xx Storm Invariance Over `Star`)**:
    An arbitrary finite burst of `cbClient4xx` events leaves the entire cluster untouched. -/
theorem distributed_cluster_client4xx_burst_invariant (cfg : ClusterConfig)
    {w0 w1 : ClusterWorld} {tr : List ClusterEvent}
    (hOnly4xx : ∀ e ∈ tr, ∃ ep t, e = ClusterEvent.cbClient4xx ep t)
    (hTrace : Star (clusterLTS cfg) w0 tr w1) :
    w1 = w0 := by
  induction hTrace with
  | refl => rfl
  | @tail s2 s3 tr0 ev _ hStep ih =>
    have hPrev4xx : ∀ x ∈ tr0, ∃ ep t, x = ClusterEvent.cbClient4xx ep t :=
      fun x hx => hOnly4xx x (by simp [hx])
    have hCur4xx : ∃ ep t, ev = ClusterEvent.cbClient4xx ep t :=
      hOnly4xx ev (by simp)
    obtain ⟨ep, t, rfl⟩ := hCur4xx
    have hW2 : s2 = w0 := ih hPrev4xx
    rw [hStep, hW2]
    have hEq := CircuitBreaker.non_fault_never_mutates cfg.cbCfg w0.breaker ep t
    cases w0
    simp [clusterStepFn, hEq]

end ProofPlane.DistributedTrace
