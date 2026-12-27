/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.FinState
import LeanBF.Theory.Cells
import LeanBF.Theory.Loader

/-!
# The Finite Machine Agrees with the Infinite One

`FinState.step` runs a program on a tape that is finite data. This module
proves that nothing is lost: reading a finite state as a `State` with
`toState` commutes with every step, exactly and not just up to some
equivalence of tapes, so the two machines run in lockstep.

The consequence that matters later is `runsTo_toState_iff`. It replaces a
statement about a relation on infinite tapes with a search, over a step
bound, through values of a computable function on finite data.

## Theorems

* `cellAt_setCell`: Replacing the current cell leaves the others alone.
* `cellAt_moveRight`: Moving right shifts every distance by one.
* `cellAt_moveLeft`: Moving left shifts every distance back by one.
* `toState_currentVal`: Both machines read the same current cell.
* `toState_setCell`: Replacing the current cell, as a `State` operation.
* `toState_moveRight`: Moving right is `State.incPtr`.
* `toState_moveLeft`: Moving left is `State.decPtr`.
* `toState_ofInput`: The blank finite tape is the blank tape.
* `stepWith_toState`: The two machines take the same step, for any cells.
* `step_toState`: The same with unbounded cells.
* `runsTo_of_runWithin`: A bounded finite run is a run.
* `runWithin_of_runsTo`: Every run is a bounded finite run.
* `runsTo_toState_iff`: Runs are exactly the bounded finite runs.
* `halts_toState_iff`: Halting is halting within some bound.
* `runsTo_ofInput_iff`: The same for a program started on a blank tape.
* `halts_ofInput_iff`: Halting from a blank tape.
-/

namespace LeanBF

namespace FinState

/-- Replacing the current cell changes the cell at distance `0` only. -/
theorem cellAt_setCell (s : FinState) (v : Nat) (d : Int) :
    (s.setCell v).cellAt d = if d = 0 then v else s.cellAt d := by
  match d with
  | .ofNat 0 => rfl
  | .ofNat (n + 1) => exact (if_neg (show ((n + 1 : Nat) : Int) ≠ 0 by omega)).symm
  | .negSucc n => rw [if_neg (by omega)]; rfl

/-- After moving right, distance `d` is what distance `d + 1` was. -/
theorem cellAt_moveRight (s : FinState) (d : Int) :
    s.moveRight.cellAt d = s.cellAt (d + 1) := by
  match d with
  | .ofNat 0 => cases h : s.right <;> simp only [cellAt, moveRight, h] <;> rfl
  | .ofNat (n + 1) => cases h : s.right <;> simp only [cellAt, moveRight, h] <;> rfl
  | .negSucc 0 => rfl
  | .negSucc (n + 1) =>
      rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega]
      rfl

/-- After moving left, distance `d` is what distance `d - 1` was. -/
theorem cellAt_moveLeft (s : FinState) (d : Int) :
    s.moveLeft.cellAt d = s.cellAt (d - 1) := by
  match d with
  | .ofNat 0 => cases h : s.left <;> simp only [cellAt, moveLeft, h] <;> rfl
  | .ofNat 1 => rfl
  | .ofNat (n + 2) =>
      have h : ((n + 2 : Nat) : Int) - 1 = ((n + 1 : Nat) : Int) := by omega
      exact (congrArg s.cellAt h).symm
  | .negSucc n =>
      rw [show Int.negSucc n - 1 = Int.negSucc (n + 1) by omega]
      cases h : s.left <;> simp only [cellAt, moveLeft, h] <;> rfl

/-- Both machines read the same current cell. -/
theorem toState_currentVal (s : FinState) : s.toState.currentVal = s.cell := by
  change s.cellAt (s.ptr - s.ptr) = s.cell
  rw [Int.sub_self]
  rfl

/-- Replacing the current cell, as the `State` operation `step` performs. -/
theorem toState_setCell (s : FinState) (v : Nat) :
    (s.setCell v).toState =
      { s.toState with tape := fun i => if i = s.ptr then v else s.toState.tape i } := by
  apply State.ext
  · rfl
  · funext i
    change (s.setCell v).cellAt (i - s.ptr) = if i = s.ptr then v else s.cellAt (i - s.ptr)
    rw [cellAt_setCell]
    by_cases h : i = s.ptr
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rfl
  · rfl

/-- Moving right is `State.incPtr`. -/
theorem toState_moveRight (s : FinState) : s.moveRight.toState = s.toState.incPtr := by
  apply State.ext
  · rfl
  · funext i
    change s.moveRight.cellAt (i - (s.ptr + 1)) = s.cellAt (i - s.ptr)
    rw [cellAt_moveRight, show i - (s.ptr + 1) + 1 = i - s.ptr by omega]
  · rfl
  · rfl

/-- Moving left is `State.decPtr`. -/
theorem toState_moveLeft (s : FinState) : s.moveLeft.toState = s.toState.decPtr := by
  apply State.ext
  · rfl
  · funext i
    change s.moveLeft.cellAt (i - (s.ptr - 1)) = s.cellAt (i - s.ptr)
    rw [cellAt_moveLeft, show i - (s.ptr - 1) - 1 = i - s.ptr by omega]
  · rfl
  · rfl

/-- The blank finite tape stands for the blank tape. -/
theorem toState_ofInput (input : List Nat) :
    (ofInput input).toState = { State.mkEmpty with input := input } := by
  apply State.ext
  · rfl
  · funext i
    change (ofInput input).cellAt (i - 0) = 0
    match i - 0 with
    | .ofNat 0 => rfl
    | .ofNat (n + 1) => rfl
    | .negSucc n => rfl
  · rfl
  · rfl

/-- The two machines take the same step, whatever a cell holds: stepping the
    finite state and then reading it as a `State` is reading it first and then
    stepping. -/
theorem stepWith_toState (cells : Cells) (prog : Program) (s : FinState) :
    LeanBF.stepWith cells prog s.toState =
      (stepWith cells prog s).map fun c => (c.1, c.2.toState) := by
  have hcur := toState_currentVal s
  -- `modifyCell` applies its function where `setCell` stores the result.
  have hmod : ∀ f : Nat → Nat, s.toState.modifyCell f = (s.setCell (f s.cell)).toState := by
    intro f
    rw [toState_setCell]
    apply State.ext
    · rfl
    · funext i
      change (if i = s.ptr then f (s.toState.tape i) else s.toState.tape i) =
        if i = s.ptr then f s.cell else s.toState.tape i
      by_cases h : i = s.ptr
      · rw [if_pos h, if_pos h, h]
        exact congrArg f hcur
      · rw [if_neg h, if_neg h]
    · rfl
    · rfl
  match prog with
  | [] => rfl
  | .inc_ptr :: rest =>
      exact congrArg (fun t => some (rest, t)) (toState_moveRight s).symm
  | .dec_ptr :: rest =>
      exact congrArg (fun t => some (rest, t)) (toState_moveLeft s).symm
  | .inc_val :: rest => exact congrArg (fun t => some (rest, t)) (hmod cells.incr)
  | .dec_val :: rest => exact congrArg (fun t => some (rest, t)) (hmod cells.decr)
  | .read :: rest =>
      exact congrArg (fun t => some (rest, t))
        (toState_setCell { s with input := s.input.tail } _).symm
  | .write :: rest =>
      change some (rest, { s.toState with output := s.toState.currentVal :: s.output }) = _
      rw [hcur]
      rfl
  | .loop body :: rest =>
      change (if s.toState.currentVal = 0 then _ else _) =
        Option.map _ (if s.cell = 0 then _ else _)
      rw [hcur]
      by_cases h : s.cell = 0
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; rfl

/-- The two machines take the same step, with unbounded cells. -/
theorem step_toState (prog : Program) (s : FinState) :
    LeanBF.step prog s.toState = (step prog s).map fun c => (c.1, c.2.toState) :=
  (stepWith_unbounded prog s.toState).symm.trans (stepWith_toState .unbounded prog s)

/-- A finite run that halts within its bound is a run of the machine. -/
theorem runsTo_of_runWithin : ∀ (n : Nat) (prog : Program) (s t : FinState),
    runWithin n prog s = some t → LeanBF.RunsTo (prog, s.toState) t.toState
  | n, [], s, t, h => by
      have hst : s = t := by cases n <;> exact Option.some.inj h
      rw [hst]
      exact LeanBF.RunsTo.halt _
  | 0, _ :: _, _, _, h => nomatch h
  | n + 1, instr :: rest, s, t, h => by
      have hstep := step_toState (instr :: rest) s
      rw [runWithin] at h
      cases hs : step (instr :: rest) s with
      | none =>
          rw [hs] at hstep
          exact absurd hstep (step_cons_ne_none instr rest s.toState)
      | some c =>
          rw [hs] at h hstep
          exact LeanBF.RunsTo.step _ _ _ _ _ hstep (runsTo_of_runWithin n c.1 c.2 t h)

/-- Every run from a finite state is a finite run within some bound. -/
theorem runWithin_of_runsTo (c : Program × State) (t : State) (h : LeanBF.RunsTo c t) :
    ∀ s : FinState, c.2 = s.toState →
      ∃ n u, runWithin n c.1 s = some u ∧ u.toState = t := by
  induction h with
  | halt s₀ => exact fun s hs => ⟨0, s, rfl, hs.symm⟩
  | step p s₀ s₁ p' t hstep _ ih =>
      intro s hs
      change s₀ = s.toState at hs
      rw [hs, step_toState] at hstep
      cases p with
      | nil => cases hstep
      | cons instr rest =>
          cases hc : step (instr :: rest) s with
          | none => rw [hc] at hstep; cases hstep
          | some c' =>
              rw [hc] at hstep
              have heq : (c'.1, c'.2.toState) = (p', s₁) := Option.some.inj hstep
              rcases ih c'.2 (congrArg Prod.snd heq).symm with ⟨n, u, hrun, hu⟩
              refine ⟨n + 1, u, ?_, hu⟩
              rw [runWithin, hc]
              rw [← congrArg Prod.fst heq] at hrun
              exact hrun

/-- The runs from a finite state are exactly the finite runs that halt within
    some bound. -/
theorem runsTo_toState_iff (prog : Program) (s : FinState) (t : State) :
    LeanBF.RunsTo (prog, s.toState) t ↔
      ∃ n u, runWithin n prog s = some u ∧ u.toState = t := by
  constructor
  · exact fun h => runWithin_of_runsTo _ t h s rfl
  · rintro ⟨n, u, hrun, rfl⟩
    exact runsTo_of_runWithin n prog s u hrun

/-- A program halts from a finite state exactly when some bound suffices. -/
theorem halts_toState_iff (prog : Program) (s : FinState) :
    halts prog s.toState ↔ ∃ n, (runWithin n prog s).isSome := by
  rw [halts_iff_exists_runsTo]
  constructor
  · rintro ⟨t, ht⟩
    rcases (runsTo_toState_iff prog s t).mp ht with ⟨n, u, hrun, _⟩
    exact ⟨n, by rw [hrun]; rfl⟩
  · rintro ⟨n, hn⟩
    rcases Option.isSome_iff_exists.mp hn with ⟨u, hu⟩
    exact ⟨u.toState, runsTo_of_runWithin n prog s u hu⟩

/-- The runs of a program from a blank tape are exactly its finite runs. -/
theorem runsTo_ofInput_iff (prog : Program) (input : List Nat) (t : State) :
    LeanBF.RunsTo (prog, { State.mkEmpty with input := input }) t ↔
      ∃ n u, runWithin n prog (ofInput input) = some u ∧ u.toState = t := by
  rw [← toState_ofInput]
  exact runsTo_toState_iff prog _ t

/-- Halting from a blank tape is halting within some bound. -/
theorem halts_ofInput_iff (prog : Program) (input : List Nat) :
    halts prog { State.mkEmpty with input := input } ↔
      ∃ n, (runWithin n prog (ofInput input)).isSome := by
  rw [← toState_ofInput]
  exact halts_toState_iff prog _

end FinState

end LeanBF
