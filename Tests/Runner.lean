/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.Runner

/-!
# Runner Tests

The run loop behind the `leanbf` command on concrete programs, and its
correctness re-asserted.
-/

namespace LeanBF.Tests

open LeanBF

/-- Rounds of any size write the same output, in the order it was written. -/
example :
    (runRounds .unbounded 3 20 (parse "++.>+++.<+.") (FinState.ofInput [])).1 = [2, 3, 3] := by
  decide

example :
    (runRounds .unbounded 100 1 (parse "++.>+++.<+.") (FinState.ofInput [])).1 = [2, 3, 3] := by
  decide

/-- A round that ends early hands over what was written so far. -/
example : (runRound .unbounded 3 (parse "+.+.") (FinState.ofInput [])).1 = [1] := by decide

/-- Going on from there writes the rest, and only the rest. -/
example :
    let r := runRound .unbounded 3 (parse "+.+.") (FinState.ofInput [])
    (runRound .unbounded 3 r.2.1 r.2.2).1 = [2] := by decide

/-- What the command writes is the output of the program's halting run. -/
example (p : Program) (l : List Nat) (k : Nat)
    (h : (runRounds .unbounded 65536 k p (FinState.ofInput l)).2.1 = []) :
    ∃ t, RunsTo (p, { State.mkEmpty with input := l }) t ∧
      t.output.reverse = (runRounds .unbounded 65536 k p (FinState.ofInput l)).1 :=
  (runRounds_correct (by omega) p l _).mp ⟨k, h, rfl⟩

example : bracketsBalanced 0 "+[>[-]<]".toList = true := by decide
example : bracketsBalanced 0 "[+".toList = false := by decide
example : bracketsBalanced 0 "+][".toList = false := by decide

end LeanBF.Tests
