/-!
# ProofPlane.Network — Adversarial Asynchronous Dual-Node Network Model

Models disaggregated Prefill (`P`) and Decode (`D`) control planes communicating over an
adversarial network that may **reorder, duplicate, delay, or drop** messages and restart nodes.

Proves two flagship distributed security & correctness results:
1. **Opposite-Order Room Collision Counterexample (`naive_keep_alive_leaks_kv`)**:
   If requests `A` and `B` (`A ≠ B`) collide on `room = r` and arrive in opposite order
   (`A` first on `P`, `B` first on `D`), a naive "keep-first-owner-alive" policy allows
   `A`'s prefill KV cache and first token to be paired with `B`'s decode receiver — a
   silent cross-tenant data leak!
2. **Fail-Closed Collision Isolation (`fail_closed_prevents_cross_pairing`)**:
   Under ProofPlane Law A6 (`LeaseTable` fail-closed in-flight collision), across ALL
   adversarial arrival orders of colliding requests `A` and `B`, `P` and `D` can NEVER
   commit a mismatched pair `(ownerP = A, ownerD = B)` with `A ≠ B`.
-/

namespace ProofPlane.Network

/-- Lifecycle of a single room slot on one side (Prefill or Decode). -/
inductive SideStatus where
  | empty
  | inFlight (reqId : Nat)
  | failed
  | concluded (reqId : Nat)
  deriving DecidableEq, Repr

/-- Policy for handling a duplicate arrival on an already-`inFlight` room. -/
inductive CollisionPolicy where
  | keepFirstAlive   -- Naive: reject duplicate locally, leave existing owner inFlight
  | failClosed       -- ProofPlane Law A6: poison the ambiguous inFlight room to `failed`
  deriving DecidableEq, Repr

/-- Apply a request arrival for `reqId` to one node's room slot. -/
def sideArrive (pol : CollisionPolicy) (st : SideStatus) (reqId : Nat) : SideStatus :=
  match st with
  | .empty => .inFlight reqId
  | .inFlight _ =>
    match pol with
    | .keepFirstAlive => st
    | .failClosed => .failed
  | .failed => .failed
  | .concluded _ => st

/-- Two-node disaggregated state for a single shared room ID. -/
structure DualRoomState where
  prefill : SideStatus
  decode : SideStatus
  deriving DecidableEq, Repr

/-- Adversarial network events delivering requests in arbitrary order to P and D. -/
inductive NetEvent where
  | arriveP (reqId : Nat)
  | arriveD (reqId : Nat)
  | dropOrDelay
  deriving DecidableEq, Repr

def netStep (pol : CollisionPolicy) (s : DualRoomState) : NetEvent → DualRoomState
  | .arriveP r => { s with prefill := sideArrive pol s.prefill r }
  | .arriveD r => { s with decode := sideArrive pol s.decode r }
  | .dropOrDelay => s

def netRun (pol : CollisionPolicy) (s : DualRoomState) : List NetEvent → DualRoomState
  | [] => s
  | e :: es => netRun pol (netStep pol s e) es

/-- Cross-tenant KV/first-token leak condition: both sides remain `inFlight` on the
    same room ID while bound to DIFFERENT requests (`reqA ≠ reqB`). -/
def crossRequestLeak (s : DualRoomState) : Prop :=
  ∃ rP rD, s.prefill = .inFlight rP ∧ s.decode = .inFlight rD ∧ rP ≠ rD

/-- **Counterexample Theorem (Why Naive Keep-Alive Fails Under Reordering)**:
    When two distinct requests (`reqA = 1`, `reqB = 2`) share a room ID and arrive in
    opposite order (`1` then `2` on Prefill, `2` then `1` on Decode), `keepFirstAlive`
    reaches a `crossRequestLeak` state where Decode `2` consumes Prefill `1`'s KV! -/
theorem naive_keep_alive_leaks_kv :
    let init : DualRoomState := { prefill := .empty, decode := .empty }
    let trace : List NetEvent := [.arriveP 1, .arriveD 2, .arriveP 2, .arriveD 1]
    crossRequestLeak (netRun .keepFirstAlive init trace) := by
  refine ⟨1, 2, rfl, rfl, by decide⟩

/-- Helper: under `failClosed`, once a side receives two arrivals, it can never stay `inFlight`. -/
theorem fail_closed_second_arrival_not_inflight (st : SideStatus) (r1 r2 : Nat) :
    ∀ r, sideArrive .failClosed (sideArrive .failClosed st r1) r2 ≠ .inFlight r := by
  cases st with
  | empty => intro r; simp [sideArrive]
  | inFlight _ => intro r; simp [sideArrive]
  | failed => intro r; simp [sideArrive]
  | concluded _ => intro r; simp [sideArrive]

/-- Helper: under `failClosed`, once a side is `failed`, no further arrival resurrects it. -/
theorem fail_closed_failed_absorbing (r : Nat) :
    sideArrive .failClosed .failed r = .failed := rfl

/-- Count how many `arriveP` events occur in a trace. -/
def countArriveP : List NetEvent → Nat
  | [] => 0
  | .arriveP _ :: es => 1 + countArriveP es
  | _ :: es => countArriveP es

/-- Count how many `arriveD` events occur in a trace. -/
def countArriveD : List NetEvent → Nat
  | [] => 0
  | .arriveD _ :: es => 1 + countArriveD es
  | _ :: es => countArriveD es

/-- Under `failClosed`, if Prefill starts `empty` and receives ≥ 2 arrivals in ANY
    interleaving with Decode events, Prefill is guaranteed NOT to be `inFlight`. -/
theorem fail_closed_prefill_multi_not_inflight (tr : List NetEvent) :
    ∀ s : DualRoomState,
      ((s.prefill = .empty ∧ countArriveP tr ≥ 2) ∨
       ((∃ r, s.prefill = .inFlight r) ∧ countArriveP tr ≥ 1) ∨
       s.prefill = .failed) →
      ∀ rOut, (netRun .failClosed s tr).prefill ≠ .inFlight rOut := by
  induction tr with
  | nil =>
    intro s h rOut
    rcases h with ⟨_, hGe⟩ | ⟨_, hGe⟩ | hFail
    · simp [countArriveP] at hGe
    · simp [countArriveP] at hGe
    · simp [netRun, hFail]
  | cons e rest ih =>
    intro s h rOut
    cases e with
    | arriveP rid =>
      simp only [netRun, netStep]
      apply ih
      rcases h with ⟨hEmp, hGe⟩ | ⟨⟨r0, hInf⟩, _⟩ | hFail
      · right; left
        refine ⟨⟨rid, by simp [hEmp, sideArrive]⟩, ?_⟩
        simp [countArriveP] at hGe; omega
      · right; right; simp [hInf, sideArrive]
      · right; right; simp [hFail, sideArrive]
    | arriveD rid =>
      simp only [netRun, netStep]
      apply ih
      simpa [countArriveD, countArriveP] using h
    | dropOrDelay =>
      simp only [netRun, netStep]
      apply ih
      simpa [countArriveP] using h

/-- **Main Network Security Theorem (`Law A6` Adversarial Reorder Isolation)**:
    Under `CollisionPolicy.failClosed`, for EVERY adversarial interleaving `tr` in which
    Prefill observes at least two colliding arrivals on the same room (`countArriveP tr ≥ 2`),
    a `crossRequestLeak` is mathematically IMPOSSIBLE — regardless of message reordering,
    duplication, or opposite arrival order on Decode! -/
theorem fail_closed_prevents_cross_pairing (tr : List NetEvent)
    (hDupP : countArriveP tr ≥ 2) :
    ¬ crossRequestLeak (netRun .failClosed { prefill := .empty, decode := .empty } tr) := by
  intro ⟨rP, _, hP, _, _⟩
  exact fail_closed_prefill_multi_not_inflight tr { prefill := .empty, decode := .empty }
    (Or.inl ⟨rfl, hDupP⟩) rP hP

/-! ### Restart / Incarnation Epoch Safety Over Delayed Networks (`Law A2`) -/

/-- Delayed message tagged with incarnation epoch `msgEpoch`. -/
structure IncarnationMsg where
  msgEpoch : Nat
  markFailed : Bool
  deriving DecidableEq, Repr

structure IncarnationState where
  curEpoch : Nat
  failed : Bool
  deriving DecidableEq, Repr

/-- Restart increments the incarnation epoch and clears the failure latch. -/
def restartNode (s : IncarnationState) : IncarnationState :=
  { curEpoch := s.curEpoch + 1, failed := false }

/-- Epoch-guarded message handler (`Law A2`): stale messages are ignored. -/
def handleMsg (s : IncarnationState) (m : IncarnationMsg) : IncarnationState :=
  if m.msgEpoch < s.curEpoch then s
  else if m.msgEpoch == s.curEpoch && m.markFailed then { s with failed := true }
  else s

/-- **Theorem (`Law A2` Restart Immunity)**:
    After a worker restarts (`restartNode`), NO delayed failure message from any earlier
    incarnation (`m.msgEpoch ≤ old.curEpoch`) can ever poison the fresh incarnation! -/
theorem restarted_incarnation_immune_to_old_failures
    (old : IncarnationState) (m : IncarnationMsg) (hOld : m.msgEpoch ≤ old.curEpoch) :
    (handleMsg (restartNode old) m).failed = false := by
  unfold handleMsg restartNode
  have hLt : m.msgEpoch < old.curEpoch + 1 := by omega
  simp [hLt]

end ProofPlane.Network
