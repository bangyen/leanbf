/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.Computability

/-!
# Computability Tests

The two directions of "Brainfuck computes exactly the computable functions"
re-asserted, and halting over all programs.
-/

namespace LeanBF.Tests

open LeanBF

/-- Running a concrete program through `evalProg`. -/
example : [7] ∈ evalProg (parse ",>,[-<+>]<.") [3, 4] := by
  have h : (FinState.runWithin 40 (parse ",>,[-<+>]<.") (FinState.ofInput [3, 4])).map
      FinState.output = some [7] := by decide
  rcases Option.map_eq_some_iff.mp h with ⟨u, hu, hout⟩
  exact (mem_evalProg_iff _ _ _).mpr
    ⟨u.toState, (FinState.runsTo_ofInput_iff _ _ _).mpr ⟨40, u, hu, rfl⟩, hout⟩

example : singletonVal [5] = some 5 := by decide
example : singletonVal [] = none := by decide
example : singletonVal [5, 6] = none := by decide

/-- Brainfuck and the `Nat.Partrec` functions are the same notion. -/
example (f : Nat →. Nat) : Nat.Partrec f ↔ ∃ B : Program, ComputesFun B f :=
  partrec_iff_computesFun f

/-- So a function that is not `Nat.Partrec` has no program. -/
example (f : Nat →. Nat) (hf : ¬ Nat.Partrec f) (B : Program) : ¬ ComputesFun B f :=
  fun hB => hf ((partrec_iff_computesFun f).mpr ⟨B, hB⟩)

/-- Halting over all programs and inputs is semidecidable and undecidable. -/
example :
    REPred (fun c : Program × List Nat => halts c.1 { State.mkEmpty with input := c.2 }) ∧
    ¬ ComputablePred
      (fun c : Program × List Nat => halts c.1 { State.mkEmpty with input := c.2 }) :=
  ⟨halting_semidecidable, halting_undecidable⟩

end LeanBF.Tests
