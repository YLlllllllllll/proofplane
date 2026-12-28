import ProofPlane.Laws

/-!
# ProofPlane.Automata.CircuitBreaker — Verified Epoch-Guarded Circuit Breaker (Laws A2 + A3 + A6)

Mathematically eliminates four real-world production bug classes found across serving engines:
1. **Stale pre-outage success healing OPEN breaker** (`vLLM #76277`, `SGLang #60209`) -> Law A2
2. **Permanent lockout without cooldown / half-open probe** (`LMCache #7686`) -> Law A3
3. **Half-open probe stampede admitting concurrent callers** (`LMCache #7686`) -> Law A3
4. **Non-fault 4xx / client-disconnect opening breaker** (`Dynamo #21330`, `SGLang #60209`) -> Law A6

Every transition uses exact integer arithmetic matching the compiled zero-dep C-ABI (`ExportABI`).
-/

namespace ProofPlane.Automata.CircuitBreaker

/-- Phase encoding (matches C-ABI: `0 = closed`, `1 = open`, `2 = halfOpen`). -/
inductive Phase where
  | closed
  | open_
  | halfOpen
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  failures : Nat
  epoch : Nat
  openUntilMs : Nat
  probeInFlight : Bool
  deriving DecidableEq, Repr

structure Config where
  maxFailures : Nat
  cooldownMs : Nat
  maxFailuresPos : maxFailures ≥ 1
  deriving Repr

def initState : State :=
  { phase := .closed, failures := 0, epoch := 0, openUntilMs := 0, probeInFlight := false }

/-- Admission check (`allow`). Returns `(allowed, nextState, admittedEpoch)`.
    - `closed`: always allowed, epoch unchanged.
    - `open_`: fails fast if `nowMs < openUntilMs`; once `nowMs ≥ openUntilMs`, transitions
      to `halfOpen`, increments `epoch`, sets `probeInFlight := true`, and admits ONE probe.
    - `halfOpen`: while `probeInFlight = true`, concurrent callers fail fast; if no probe
      is in flight (e.g., reset/expired), admits one probe with bumped `epoch`. -/
def allow (cfg : Config) (s : State) (nowMs : Nat) : Bool × State × Nat :=
  match s.phase with
  | .closed => (true, s, s.epoch)
  | .open_ =>
    if nowMs < s.openUntilMs then
      (false, s, s.epoch)
    else
      let e' := s.epoch + 1
      let s' : State :=
        { s with
          phase := .halfOpen
          epoch := e'
          openUntilMs := nowMs + cfg.cooldownMs
          probeInFlight := true }
      (true, s', e')
  | .halfOpen =>
    if s.probeInFlight then
      (false, s, s.epoch)
    else
      let e' := s.epoch + 1
      let s' : State :=
        { s with
          epoch := e'
          openUntilMs := nowMs + cfg.cooldownMs
          probeInFlight := true }
      (true, s', e')

/-- Record completion success tagged with caller's admission `msgEpoch`.
    - Stale epoch (`msgEpoch < s.epoch`): strict no-op (Law A2).
    - While `open_`: strict no-op (pre-open or late success NEVER closes `open_` breaker!).
    - In `closed`: resets failure streak to 0.
    - In `halfOpen` with `msgEpoch ≥ s.epoch`: closes breaker cleanly and bumps epoch. -/
def recordSuccess (s : State) (msgEpoch : Nat) : State :=
  if msgEpoch < s.epoch then s
  else
    match s.phase with
    | .open_ => s
    | .closed => { s with failures := 0 }
    | .halfOpen =>
      { phase := .closed
        failures := 0
        epoch := s.epoch + 1
        openUntilMs := 0
        probeInFlight := false }

/-- Record failure tagged with `msgEpoch` and `isFault` (Law A6: 4xx/cancel has `isFault = false`).
    - `isFault = false` or stale epoch (`msgEpoch < s.epoch`): strict no-op.
    - In `halfOpen`: re-opens immediately with bumped `epoch` and fresh `cooldownMs`.
    - In `open_`: extends cooldown with bumped `epoch`.
    - In `closed`: increments streak; if `streak ≥ maxFailures`, trips `open_` with bumped `epoch`. -/
def recordFailure (cfg : Config) (s : State) (msgEpoch : Nat) (isFault : Bool) (nowMs : Nat) : State :=
  if !isFault || msgEpoch < s.epoch then s
  else
    match s.phase with
    | .halfOpen =>
      { phase := .open_
        failures := s.failures + 1
        epoch := s.epoch + 1
        openUntilMs := nowMs + cfg.cooldownMs
        probeInFlight := false }
    | .open_ =>
      { s with
        failures := s.failures + 1
        epoch := s.epoch + 1
        openUntilMs := nowMs + cfg.cooldownMs
        probeInFlight := false }
    | .closed =>
      let f' := s.failures + 1
      if f' ≥ cfg.maxFailures then
        { phase := .open_
          failures := f'
          epoch := s.epoch + 1
          openUntilMs := nowMs + cfg.cooldownMs
          probeInFlight := false }
      else
        { s with failures := f' }

/-! ### Formal Safety, Epoch, Liveness & Non-Vacuity Theorems -/

/-- **Theorem CB-1 (Law A2 — Stale Success Cannot Heal OPEN Breaker)**:
    No matter what `msgEpoch` arrives, `recordSuccess` can NEVER transition an `open_`
    breaker out of `open_` (directly rules out `vLLM #76277` and `SGLang #60209`). -/
theorem open_immune_to_recordSuccess (s : State) (msgEpoch : Nat) (hOpen : s.phase = .open_) :
    recordSuccess s msgEpoch = s := by
  unfold recordSuccess
  split
  · rfl
  · simp [hOpen]

/-- **Theorem CB-2 (Law A2 — Stale Epoch Is Strictly No-Op on Success & Failure)**: -/
theorem stale_epoch_noop (cfg : Config) (s : State) (msgEpoch : Nat) (isFault : Bool) (nowMs : Nat)
    (hStale : msgEpoch < s.epoch) :
    recordSuccess s msgEpoch = s ∧ recordFailure cfg s msgEpoch isFault nowMs = s := by
  constructor
  · simp [recordSuccess, hStale]
  · simp [recordFailure, hStale]

/-- **Theorem CB-3 (Law A6 — Non-Fault Client 4xx / Cancel Never Trips or Mutates Breaker)**:
    Directly rules out `Dynamo #21330` and `SGLang #60209` `ClientDisconnect`. -/
theorem non_fault_never_mutates (cfg : Config) (s : State) (msgEpoch nowMs : Nat) :
    recordFailure cfg s msgEpoch false nowMs = s := by
  simp [recordFailure]

/-- **Theorem CB-4 (Law A3 — Half-Open Single-Probe Exclusivity)**:
    Immediately after cooldown expires and `allow` admits a half-open probe, any
    concurrent `allow` call fails fast (`allowed = false`) with no stampede. -/
theorem half_open_single_probe_exclusivity (cfg : Config) (s : State) (nowMs nowMs2 : Nat)
    (hOpen : s.phase = .open_) (hExpired : s.openUntilMs ≤ nowMs) :
    let r1 := allow cfg s nowMs
    r1.1 = true ∧ r1.2.1.phase = .halfOpen ∧ r1.2.1.probeInFlight = true ∧
    (allow cfg r1.2.1 nowMs2).1 = false := by
  have hNotLt : ¬ (nowMs < s.openUntilMs) := by omega
  simp [allow, hOpen, hNotLt]

/-- **Theorem CB-5 (Law A3 — Bounded Cooldown Recovery Liveness)**:
    Every `open_` breaker is guaranteed to admit a recovery probe at `t = s.openUntilMs`,
    and if that probe succeeds, the breaker returns to `closed` (`failures = 0`).
    Directly rules out `LMCache #7686` permanent lockout! -/
theorem bounded_cooldown_recovery (cfg : Config) (s : State) (hOpen : s.phase = .open_) :
    let r := allow cfg s s.openUntilMs
    r.1 = true ∧ (recordSuccess r.2.1 r.2.2).phase = .closed ∧
    (recordSuccess r.2.1 r.2.2).failures = 0 := by
  have hNotLt : ¬ (s.openUntilMs < s.openUntilMs) := Nat.lt_irrefl _
  simp [allow, recordSuccess, hOpen, hNotLt]

/-- **Theorem CB-6 (Law A2 — Epoch Monotonicity Across All Transitions)**: -/
theorem epoch_monotone_all (cfg : Config) (s : State) (msgEpoch nowMs : Nat) (isFault : Bool) :
    s.epoch ≤ (allow cfg s nowMs).2.1.epoch ∧
    s.epoch ≤ (recordSuccess s msgEpoch).epoch ∧
    s.epoch ≤ (recordFailure cfg s msgEpoch isFault nowMs).epoch := by
  refine ⟨?_, ?_, ?_⟩
  · unfold allow
    cases s.phase <;> simp <;> split <;> simp
  · unfold recordSuccess
    split
    · exact Nat.le_refl _
    · cases s.phase <;> simp
  · unfold recordFailure
    split
    · exact Nat.le_refl _
    · cases s.phase
      · simp; split <;> simp
      · simp
      · simp

/-- **Law A3 Explicit Ranking Function Instantiation** (`open_ -> 2`, `halfOpen -> 1`, `closed -> 0`):
    Proves that from ANY phase, fair cooldown + healthy probe steps strictly decrease
    the rank and converge to `closed` in at most 2 steps. -/
def recoveryRank (s : State) : Nat :=
  match s.phase with
  | .closed => 0
  | .halfOpen => 1
  | .open_ => 2

def fairRecoveryStep (cfg : Config) (s : State) : State :=
  match s.phase with
  | .closed => s
  | .open_ => (allow cfg s s.openUntilMs).2.1
  | .halfOpen => recordSuccess s s.epoch

def livenessModel (cfg : Config) : ProofPlane.RankedLiveness State where
  goal s := s.phase = .closed
  rank := recoveryRank
  fairStep := fairRecoveryStep cfg
  strictDecrease := by
    intro s hNotClosed
    cases hP : s.phase with
    | closed => exact absurd hP hNotClosed
    | open_ =>
      have hNotLt : ¬ (s.openUntilMs < s.openUntilMs) := Nat.lt_irrefl _
      simp [recoveryRank, fairRecoveryStep, allow, hP, hNotLt]
    | halfOpen =>
      simp [recoveryRank, fairRecoveryStep, recordSuccess, hP]

/-- **Theorem CB-7 (Explicit Bounded Convergence via Law A3 Meta-Theorem)**: -/
theorem converges_to_closed_in_at_most_2_steps (cfg : Config) (s : State) :
    ∃ k ≤ 2, ((livenessModel cfg).iter k s).phase = .closed := by
  apply ProofPlane.law3_bounded_convergence (livenessModel cfg) 2 s
  cases hP : s.phase <;> simp [livenessModel, recoveryRank, hP]

/-- **Non-Vacuity Witness**: both tripping open and recovering closed are reachable. -/
theorem nonvac_trip_and_recover :
    let cfg : Config := ⟨2, 30000, by decide⟩
    let s1 := recordFailure cfg initState 0 true 100
    let s2 := recordFailure cfg s1 0 true 200
    let r3 := allow cfg s2 30200
    let s4 := recordSuccess r3.2.1 r3.2.2
    s1.phase = .closed ∧ s2.phase = .open_ ∧ r3.1 = true ∧ s4.phase = .closed := by
  decide

end ProofPlane.Automata.CircuitBreaker
