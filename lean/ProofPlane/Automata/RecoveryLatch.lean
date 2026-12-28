import ProofPlane.Laws

/-!
# ProofPlane.Automata.RecoveryLatch — Verified Commit-Before-Release Recovery (Laws A4 + A2 + A3)

Mathematically eliminates the sleep/wake/pause/drain recovery-loss bug class (`Dynamo #21331`,
where TRT-LLM `HandlerBase` and vLLM `BaseWorkerHandler` cleared recovery flags BEFORE
`register_endpoint_instance()` succeeded, causing subsequent retries to early-return
"already awake/resumed" while the worker stayed permanently invisible to discovery).

Guarantees:
1. **Commit-Before-Release (`Law A4`)**: `endpointUnregistered` and `rejectNew` NEVER clear
   until `commitRegistered(gen)` observes matching generation `gen = s.generation`.
2. **Retryable Partial Failure (`Law A4 + A3`)**: if `register_endpoint_instance()` fails
   (`failRegister`), the next `beginResume` NEVER early-returns `"already serving"` and
   cleanly retries registration without redundant engine resume.
3. **Stale Async Callback Immunity (`Law A2`)**: a stale `commitRegistered(oldGen)` with
   `oldGen < s.generation` is a strict no-op.
4. **Explicit Bounded Convergence (`Law A3`)**: `rank ∈ {0, 1, 2}` strictly decreases along
   successful recovery steps (`paused(2) → resuming(1) → serving(0)`).
-/

namespace ProofPlane.Automata.RecoveryLatch

/-- Worker lifecycle phase (C-ABI: `0=serving, 1=paused, 2=resuming`). -/
inductive Phase where
  | serving
  | paused
  | resuming
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  endpointUnregistered : Bool
  rejectNew : Bool
  generation : Nat
  deriving DecidableEq, Repr

/-- Resume action returned to the worker runtime (C-ABI: `0=alreadyServing, 1=resumeEngineAndRegister, 2=registerOnly`). -/
inductive ResumeAction where
  | alreadyServing
  | resumeEngineAndRegister
  | registerOnly
  deriving DecidableEq, Repr

def initServing : State :=
  { phase := .serving, endpointUnregistered := false, rejectNew := false, generation := 0 }

/-- Enter pause/sleep: sets `rejectNew := true` and bumps `generation`. -/
def beginPause (s : State) : State :=
  { phase := .paused
    endpointUnregistered := s.endpointUnregistered
    rejectNew := true
    generation := s.generation + 1 }

/-- Record that `unregister_endpoint_instance()` succeeded. -/
def markUnregistered (s : State) : State :=
  { s with endpointUnregistered := true }

/-- Attempt resume / wake_up. Returns `(action, nextState, attemptGen)`.
    - **Law A4**: ONLY returns `alreadyServing` when `phase == .serving ∧ !endpointUnregistered ∧ !rejectNew`!
    - If `phase == .paused`: instructs runtime to resume engine AND register (`resumeEngineAndRegister`),
      moving to `phase := .resuming` while KEEPING `endpointUnregistered` and `rejectNew` intact!
    - If already `resuming` (or `serving` with leftover `endpointUnregistered`/`rejectNew`):
      instructs runtime to retry registration only (`registerOnly`), skipping redundant engine wake! -/
def beginResume (s : State) : ResumeAction × State × Nat :=
  if s.phase == .serving && !s.endpointUnregistered && !s.rejectNew then
    (.alreadyServing, s, s.generation)
  else
    let g' := s.generation + 1
    let act := if s.phase == .paused then ResumeAction.resumeEngineAndRegister else ResumeAction.registerOnly
    let s' : State := { s with phase := .resuming, generation := g' }
    (act, s', g')

/-- Called ONLY AFTER `await register_endpoint_instance()` succeeds for `attemptGen`.
    - Stale `attemptGen < s.generation`: strict no-op (Law A2).
    - Matching generation in `resuming`: atomically clears `endpointUnregistered`, `rejectNew`,
      and enters `serving`. -/
def commitRegistered (s : State) (attemptGen : Nat) : State :=
  if attemptGen < s.generation then s
  else if s.phase == .resuming then
    { phase := .serving
      endpointUnregistered := false
      rejectNew := false
      generation := s.generation + 1 }
  else s

/-- Called when `register_endpoint_instance()` throws a transient error.
    Preserves `endpointUnregistered` and `rejectNew` intact in `resuming` so retry succeeds! -/
def failRegister (s : State) (attemptGen : Nat) : State :=
  if attemptGen < s.generation then s
  else { s with phase := .resuming }

/-! ### Formal Safety, Commit-Before-Release, Epoch & Liveness Theorems -/

/-- **Theorem RL-1 (Law A4 — Never False Early-Return While Unregistered or Rejecting)**:
    Directly eliminates `Dynamo #21331`: whenever `endpointUnregistered = true` OR
    `rejectNew = true`, `beginResume` NEVER returns `alreadyServing`! -/
theorem never_early_return_while_unregistered (s : State)
    (hPending : s.endpointUnregistered = true ∨ s.rejectNew = true) :
    (beginResume s).1 ≠ .alreadyServing := by
  unfold beginResume
  rcases hPending with h | h <;> simp [h] <;> split <;> decide

/-- **Theorem RL-2 (Law A4 — Transient Registration Failure Preserves Full Retryability)**:
    If a worker was paused & unregistered, calls `beginResume`, and registration fails
    (`failRegister`), then:
    1. `endpointUnregistered` remains `true` and `rejectNew` remains `true`;
    2. A subsequent retry calls `registerOnly` (never `alreadyServing`, never double-resuming engine);
    3. When that retry commits (`commitRegistered`), the worker cleanly returns to `serving`! -/
theorem transient_register_failure_recovers_on_retry (s0 : State) :
    let s1 := markUnregistered (beginPause s0)
    let (act1, s2, g1) := beginResume s1
    let s3 := failRegister s2 g1
    let (act2, s4, g2) := beginResume s3
    let s5 := commitRegistered s4 g2
    act1 = .resumeEngineAndRegister ∧
    s3.endpointUnregistered = true ∧
    s3.rejectNew = true ∧
    act2 = .registerOnly ∧
    s5.phase = .serving ∧
    s5.endpointUnregistered = false ∧
    s5.rejectNew = false := by
  simp [beginPause, markUnregistered, beginResume, failRegister, commitRegistered]

/-- **Theorem RL-3 (Law A2 — Stale Commit Callback Ignored)**: -/
theorem stale_commit_is_noop (s : State) (attemptGen : Nat) (hStale : attemptGen < s.generation) :
    commitRegistered s attemptGen = s ∧ failRegister s attemptGen = s := by
  simp [commitRegistered, failRegister, hStale]

/-- **Law A3 Explicit Ranking Function (`clean serving=0`, `resuming=1`, `paused or serving+pending=2`)**: -/
def recoveryRank (s : State) : Nat :=
  if s.phase == .serving && !s.endpointUnregistered && !s.rejectNew then 0
  else if s.phase == .resuming then 1
  else 2

def fairStep (s : State) : State :=
  if s.phase == .serving && !s.endpointUnregistered && !s.rejectNew then s
  else if s.phase == .resuming then commitRegistered s s.generation
  else (beginResume s).2.1

def livenessModel : ProofPlane.RankedLiveness State where
  goal s := s.phase = .serving ∧ s.endpointUnregistered = false ∧ s.rejectNew = false
  rank := recoveryRank
  fairStep := fairStep
  strictDecrease := by
    intro s hNotGoal
    cases hP : s.phase <;> cases hU : s.endpointUnregistered <;> cases hR : s.rejectNew <;>
      simp [recoveryRank, fairStep, beginResume, commitRegistered, hP, hU, hR] at hNotGoal ⊢

/-- **Theorem RL-4 (Law A3 — Bounded 2-Step Convergence to Clean Serving)**: -/
theorem converges_to_clean_serving_in_2_steps (s : State) :
    ∃ k ≤ 2,
      let s' := livenessModel.iter k s
      s'.phase = .serving ∧ s'.endpointUnregistered = false ∧ s'.rejectNew = false := by
  apply ProofPlane.law3_bounded_convergence livenessModel 2 s
  cases hP : s.phase <;> cases hU : s.endpointUnregistered <;> cases hR : s.rejectNew <;>
    simp [livenessModel, recoveryRank, hP, hU, hR]

/-- **Non-Vacuity Witness**: -/
theorem nonvac_recovery_latch :
    let s1 := markUnregistered (beginPause initServing)
    let (a1, s2, g1) := beginResume s1
    let s3 := failRegister s2 g1
    let (a2, s4, g2) := beginResume s3
    let s5 := commitRegistered s4 g2
    let (a3, _, _) := beginResume s5
    a1 = .resumeEngineAndRegister ∧ a2 = .registerOnly ∧ a3 = .alreadyServing := by
  decide

end ProofPlane.Automata.RecoveryLatch
