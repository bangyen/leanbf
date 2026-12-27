/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.FinState

/-!
# Finite State Tests

The finite machine run on concrete programs, and its correspondence with
`State` re-asserted.
-/

namespace LeanBF.Tests

open LeanBF

/-- Adding two inputs, run on the finite tape. -/
example : (FinState.runWithin 40 (parse ",>,[-<+>]<.") (FinState.ofInput [3, 4])).map
    FinState.output = some [7] := by decide

/-- A bound that is too small gives no answer, rather than a wrong one. -/
example : FinState.runWithin 5 (parse ",>,[-<+>]<.") (FinState.ofInput [3, 4]) = none := by
  decide

/-- The tape extends to the left as well as the right. -/
example : (FinState.runWithin 4 (parse "<+>>") (FinState.ofInput [])).map
    (fun s => (s.ptr, s.left, s.cell, s.right)) = some (1, [0, 1], 0, []) := by decide

/-- Reading at the end of the input stores `0`. -/
example : (FinState.runWithin 2 (parse "+,") (FinState.ofInput [])).map
    FinState.cell = some 0 := by decide

/-- The two machines take the same step from any finite state. -/
example (p : Program) (s : FinState) :
    step p s.toState = (FinState.step p s).map fun c => (c.1, c.2.toState) :=
  FinState.step_toState p s

/-- A bounded run on finite data settles a statement about the real machine. -/
example : ∃ t, RunsTo (parse ",>,[-<+>]<.", { State.mkEmpty with input := [3, 4] }) t ∧
    t.output = [7] := by
  have h : (FinState.runWithin 40 (parse ",>,[-<+>]<.") (FinState.ofInput [3, 4])).map
      FinState.output = some [7] := by decide
  rcases Option.map_eq_some_iff.mp h with ⟨u, hu, hout⟩
  exact ⟨u.toState, (FinState.runsTo_ofInput_iff _ _ _).mpr ⟨40, u, hu, rfl⟩, hout⟩

/-- A loop that never ends halts within no bound. -/
example (p : Program) (l : List Nat) (h : ¬ halts p { State.mkEmpty with input := l }) (n : Nat) :
    (FinState.runWithin n p (FinState.ofInput l)).isSome = false :=
  Bool.eq_false_iff.mpr fun hn => h ((FinState.halts_ofInput_iff p l).mpr ⟨n, hn⟩)

end LeanBF.Tests
