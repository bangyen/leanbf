/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Recursion

/-!
# Rice's Theorem Tests

Questions about programs that no algorithm answers, and a program that knows
its own number.
-/

namespace LeanBF.Tests

open LeanBF

/-- No algorithm tells which programs halt with one number on input `0`. -/
example : ¬ ComputablePred fun B : Program => (progFun B 0).Dom := by
  intro h
  have hnone := brainfuck_rice {f | (f 0).Dom} h
    (Nat.Partrec.of_primrec Nat.Primrec.zero) Nat.Partrec.none trivial
  exact hnone

/-- None tells which programs do the same as the empty one. -/
example : ¬ ComputablePred fun B : Program => progFun B = progFun [] :=
  equivalence_undecidable []

/-- `[-]` prefixed to any program is one thing an algorithm can do to it. -/
example : ∃ B : Program, progFun (Compiler.clearHere ++ B) = progFun B :=
  brainfuck_fixed_point (Primrec.list_append.comp (Primrec.const _) Primrec.id).to_comp

example : ∃ B : Program, ∀ n, progFun B n = Part.some (Encodable.encode B) := exists_quine

/-- `scaleCell 2` starts with `n` and ends with `(2 * n + 1) * 4`. -/
example : (run 400 (.read :: (scaleCell 2 ++ [.write])) { State.mkEmpty with input := [3] }).map
    (fun s => s.output) = some [28] := by
  decide +kernel

end LeanBF.Tests
