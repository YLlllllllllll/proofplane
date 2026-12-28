import ProofPlane.Laws

/-!
# ProofPlane.Automata.ElasticController — Verified Hysteresis Role Switcher (Laws A5 + A4 + A1)

Mathematically governs dynamic Prefill ↔ Decode elastic role switching (and generic
heterogeneous worker-pool autoscaling) with:
1. **Hard Decode Safety Floor (`nDecode ≥ dFloor`)**: eliminates `48P:16D` decode collapse.
2. **Universal Parameterized Hysteresis Deadband (`expandKvMax < reclaimKvMin`)**:
   proves anti-oscillation for ALL valid threshold parameterizations (`GlobalMeta M3`),
   not just one hardcoded constant.
3. **Drain-Before-Switch (`draining = 0`)**: forbids expanding P while any drain is active.
4. **Strict Accelerator Conservation (`nP' + nD' = nP + nD`)**: zero lost workers/cards.
-/

namespace ProofPlane.Automata.ElasticController

/-- Action encoding (C-ABI: `0 = hold`, `1 = expandP`, `2 = reclaimD`). -/
inductive Action where
  | hold
  | expandP
  | reclaimD
  deriving DecidableEq, Repr

structure Params where
  dFloor : Nat
  pFloor : Nat
  expandKvMaxMilli : Nat
  reclaimKvMinMilli : Nat
  deadband : expandKvMaxMilli < reclaimKvMinMilli
  deriving Repr

structure ClusterState where
  nPrefill : Nat
  nDecode : Nat
  draining : Nat
  cooldownUntilMs : Nat
  deriving DecidableEq, Repr

structure Telemetry where
  dKvMilli : Nat
  pQueueWaitMs : Nat
  pExpandTriggerWaitMs : Nat
  nowMs : Nat
  deriving DecidableEq, Repr

/-- Pure verified decision step. Returns `(action, nextState)`.
    - Reclaim D (emergency protection) preempts cooldown when `dKvMilli ≥ reclaimKvMinMilli`
      and `nPrefill > pFloor`.
    - Expand P is only allowed when cooldown expired, `draining = 0`, `nDecode > dFloor`,
      `pQueueWaitMs ≥ pExpandTriggerWaitMs`, AND `dKvMilli ≤ expandKvMaxMilli`! -/
def step (p : Params) (s : ClusterState) (t : Telemetry) (cooldownMs : Nat) :
    Action × ClusterState :=
  if t.dKvMilli ≥ p.reclaimKvMinMilli && s.nPrefill > p.pFloor then
    (.reclaimD,
      { s with
        nPrefill := s.nPrefill - 1
        nDecode := s.nDecode + 1
        cooldownUntilMs := t.nowMs + cooldownMs })
  else if t.nowMs ≥ s.cooldownUntilMs && s.draining == 0 && s.nDecode > p.dFloor &&
          t.pQueueWaitMs ≥ t.pExpandTriggerWaitMs && t.dKvMilli ≤ p.expandKvMaxMilli then
    (.expandP,
      { s with
        nPrefill := s.nPrefill + 1
        nDecode := s.nDecode - 1
        cooldownUntilMs := t.nowMs + cooldownMs })
  else
    (.hold, s)

/-! ### Formal Safety, Conservation, Anti-Oscillation & Non-Vacuity Theorems -/

/-- **Theorem EC-1 (Law A5 — Hard Decode Floor Invariant)**:
    If `s.nDecode ≥ p.dFloor`, then after EVERY transition `s'.nDecode ≥ p.dFloor`! -/
theorem d_floor_preserved (p : Params) (s : ClusterState) (t : Telemetry) (cd : Nat)
    (hFloor : s.nDecode ≥ p.dFloor) :
    (step p s t cd).2.nDecode ≥ p.dFloor := by
  unfold step
  split
  · simp; omega
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      simp; omega
    · exact hFloor

/-- **Theorem EC-2 (Law A5 — Hard Prefill Floor Invariant)**: -/
theorem p_floor_preserved (p : Params) (s : ClusterState) (t : Telemetry) (cd : Nat)
    (hFloor : s.nPrefill ≥ p.pFloor) :
    (step p s t cd).2.nPrefill ≥ p.pFloor := by
  unfold step
  split
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    simp; omega
  · split
    · simp; omega
    · exact hFloor

/-- **Theorem EC-3 (Law A1 — Strict Accelerator Conservation)**:
    Every step preserves `nPrefill + nDecode` identically (zero lost nodes/GPUs/NPUs). -/
theorem total_workers_conserved (p : Params) (s : ClusterState) (t : Telemetry) (cd : Nat) :
    (step p s t cd).2.nPrefill + (step p s t cd).2.nDecode = s.nPrefill + s.nDecode := by
  unfold step
  split
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    simp; omega
  · split
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      simp; omega
    · rfl

/-- **Theorem EC-4 (Law A4 — Drain-Before-Expand Gate)**:
    While any drain operation is active (`s.draining > 0`), the controller NEVER expands P. -/
theorem drain_blocks_expandP (p : Params) (s : ClusterState) (t : Telemetry) (cd : Nat)
    (hDrain : s.draining > 0) :
    (step p s t cd).1 ≠ .expandP := by
  have hNe : (s.draining == 0) = false := by simp; omega
  unfold step
  split
  · simp
  · simp [hNe]

/-- **Law A5 Hysteresis Controller Instantiation (Universal Parameterized Deadband)**:
    Proves that for ANY `Params` satisfying `expandKvMaxMilli < reclaimKvMinMilli`,
    expand-eligible and reclaim-eligible observations are strictly disjoint! -/
def hysteresisModel (p : Params) : ProofPlane.HysteresisController Telemetry where
  metric t := t.dKvMilli
  expandMax := p.expandKvMaxMilli
  reclaimMin := p.reclaimKvMinMilli
  deadband := p.deadband
  wantsExpand t := t.dKvMilli ≤ p.expandKvMaxMilli
  wantsReclaim t := p.reclaimKvMinMilli ≤ t.dKvMilli
  expandBound _ h := h
  reclaimBound _ h := h

/-- **Theorem EC-5 (Law A5 — Universal Anti-Oscillation)**: -/
theorem expand_and_reclaim_mutually_exclusive (p : Params) (t : Telemetry) :
    ¬ (t.dKvMilli ≤ p.expandKvMaxMilli ∧ p.reclaimKvMinMilli ≤ t.dKvMilli) :=
  ProofPlane.law5_hysteresis_disjoint (hysteresisModel p) t

/-- **Non-Vacuity Witness**: all three actions (`expandP`, `reclaimD`, `hold`) are reachable. -/
theorem nonvac_elastic_actions :
    let p : Params := ⟨3, 2, 480, 550, by decide⟩
    let s : ClusterState := ⟨4, 4, 0, 0⟩
    (step p s ⟨300, 5000, 2000, 100⟩ 60000).1 = .expandP ∧
    (step p s ⟨600, 5000, 2000, 100⟩ 60000).1 = .reclaimD ∧
    (step p s ⟨510, 5000, 2000, 100⟩ 60000).1 = .hold := by
  decide

end ProofPlane.Automata.ElasticController
