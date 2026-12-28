import ProofPlane.Laws

/-!
# ProofPlane.Automata.BankerGate — Verified Deadlock-Free KV Admission Controller (Laws A1 + A3 + A6)

Mathematically eliminates three critical admission-control failures:
1. **Empty-cluster permanent deadlock** (`Dynamo DYN-V43-2` `DuruGate` + C21): when a single
   long-context request has `needKv > safeCap` on an otherwise empty cluster, blocking it
   causes infinite starvation; `emptyBypass` admits it iff `usedKv = 0 ∧ pendingKv = 0 ∧ inflight = 0`.
2. **Stale / failed scrape bypass** (`FFI-A2` / Law A6): when metrics scrape fails (`scrapeOk = false`)
   or `safeCap = 0` or `maxSlots = 0`, admission strictly fails closed!
3. **KV over-admission / OOM preemption storm** (C1/C2/C13): for every non-empty admission,
   `usedKv + pendingKv + needKv ≤ safeCap ∧ inflight < maxSlots` holds unconditionally!
-/

namespace ProofPlane.Automata.BankerGate

/-- Reason codes matching C-ABI (`0=admitNormal, 1=admitEmptyBypass, 2=denyScrape, 3=denySlots, 4=denyKv`). -/
inductive Decision where
  | admitNormal
  | admitEmptyBypass
  | denyScrape
  | denySlots
  | denyKv
  deriving DecidableEq, Repr

def Decision.isAdmit : Decision → Bool
  | .admitNormal => true
  | .admitEmptyBypass => true
  | _ => false

structure Input where
  usedKv : Nat
  pendingKv : Nat
  needKv : Nat
  safeCap : Nat
  inflight : Nat
  maxSlots : Nat
  scrapeOk : Bool
  deriving DecidableEq, Repr

def decide (inp : Input) : Decision :=
  if !inp.scrapeOk || inp.safeCap == 0 || inp.maxSlots == 0 then
    .denyScrape
  else if inp.inflight ≥ inp.maxSlots then
    .denySlots
  else if inp.usedKv == 0 && inp.pendingKv == 0 && inp.inflight == 0 then
    .admitEmptyBypass
  else if inp.usedKv + inp.pendingKv + inp.needKv ≤ inp.safeCap then
    .admitNormal
  else
    .denyKv

/-! ### Formal Safety, Liveness & Non-Vacuity Theorems -/

/-- **Theorem BG-1 (Law A6 — Total Scrape-Failure Fail-Closed)**:
    If telemetry scrape fails or capacity is zero, BankerGate NEVER admits. -/
theorem scrape_failure_fails_closed (inp : Input)
    (hBad : inp.scrapeOk = false ∨ inp.safeCap = 0 ∨ inp.maxSlots = 0) :
    (decide inp).isAdmit = false := by
  unfold decide
  rcases hBad with h | h | h <;> simp [h, Decision.isAdmit]

/-- **Theorem BG-2 (Law A3 — Empty-Cluster Progress / Deadlock-Freedom)**:
    On a healthy empty cluster (`usedKv = pendingKv = inflight = 0`, `safeCap > 0`, `maxSlots > 0`),
    ANY request (even if `needKv > safeCap`!) is admitted — making empty-cluster deadlock
    (`Dynamo DYN-V43-2`) mathematically impossible! -/
theorem empty_cluster_always_progresses (inp : Input)
    (hOk : inp.scrapeOk = true) (hCap : inp.safeCap > 0) (hSlots : inp.maxSlots > 0)
    (hEmpty : inp.usedKv = 0 ∧ inp.pendingKv = 0 ∧ inp.inflight = 0) :
    decide inp = .admitEmptyBypass ∧ (decide inp).isAdmit = true := by
  obtain ⟨hU, hP, hI⟩ := hEmpty
  have hCapNe : (inp.safeCap == 0) = false := by simp; omega
  have hSlotsNe : (inp.maxSlots == 0) = false := by simp; omega
  have hNotGe : ¬ (0 ≥ inp.maxSlots) := by omega
  simp [decide, hOk, hCapNe, hSlotsNe, hU, hP, hI, hNotGe, Decision.isAdmit]

/-- **Theorem BG-3 (Law A1 — Non-Empty KV & Slot Conservation)**:
    Every admission when the cluster is non-empty (`usedKv + pendingKv + inflight > 0`)
    mathematically guarantees `usedKv + pendingKv + needKv ≤ safeCap` AND `inflight < maxSlots`! -/
theorem nonempty_admission_conserves_capacity (inp : Input)
    (hNonEmpty : inp.usedKv > 0 ∨ inp.pendingKv > 0 ∨ inp.inflight > 0)
    (hAdmit : (decide inp).isAdmit = true) :
    inp.usedKv + inp.pendingKv + inp.needKv ≤ inp.safeCap ∧ inp.inflight < inp.maxSlots := by
  unfold decide at hAdmit
  split at hAdmit
  · simp [Decision.isAdmit] at hAdmit
  · rename_i hHealthy
    split at hAdmit
    · simp [Decision.isAdmit] at hAdmit
    · rename_i hSlotLt
      have hInfLt : inp.inflight < inp.maxSlots := by omega
      split at hAdmit
      · rename_i hEmp
        simp only [Bool.and_eq_true, beq_iff_eq] at hEmp
        rcases hNonEmpty with h | h | h <;> omega
      · split at hAdmit
        · rename_i hKvOk
          exact ⟨hKvOk, hInfLt⟩
        · simp [Decision.isAdmit] at hAdmit

/-- **Theorem BG-4 (Law A1 — Slot Bound Holds Universally Even Under EmptyBypass)**: -/
theorem admission_always_respects_slots (inp : Input) (hAdmit : (decide inp).isAdmit = true) :
    inp.inflight < inp.maxSlots := by
  unfold decide at hAdmit
  split at hAdmit
  · simp [Decision.isAdmit] at hAdmit
  · split at hAdmit
    · simp [Decision.isAdmit] at hAdmit
    · omega

/-- **Non-Vacuity Witness**: admitNormal, admitEmptyBypass, and denyKv are all reachable. -/
theorem nonvac_banker_decisions :
    decide ⟨100, 50, 200, 1000, 2, 16, true⟩ = .admitNormal ∧
    decide ⟨0, 0, 5000, 1000, 0, 16, true⟩ = .admitEmptyBypass ∧
    decide ⟨800, 150, 200, 1000, 2, 16, true⟩ = .denyKv ∧
    decide ⟨0, 0, 100, 1000, 0, 16, false⟩ = .denyScrape := by
  decide

end ProofPlane.Automata.BankerGate
