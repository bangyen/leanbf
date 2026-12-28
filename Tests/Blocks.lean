/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.Blocks

/-!
# Building Block Tests

The blocks are what the idioms parse to, and they join up inside a larger
program.
-/

namespace LeanBF.Tests

open LeanBF

example : parse "[-]" = Compiler.clearHere := rfl
example : parse "[->+<]" = moveTo 1 := rfl
example : parse "[-<+>]" = moveTo (-1) := rfl
example : parse "[->>>+<<<]" = moveTo 3 := rfl
example : parse "[->+>+<<]" = copyTo 1 2 := rfl

/-- `[-]>[-]` clears two cells, wherever the pointer is and with bytes. -/
example (p : Int) (T : Int → Nat) (i o : List Nat) (h : ∀ j, T j < 256) :
    ∃ t, BigStep .byte (parse "[-]>[-]") ⟨p, T, i, o⟩ t ∧ t.tape p = 0 ∧ t.tape (p + 1) = 0 := by
  have hnext : Function.update T p 0 (p + 1) < 256 := by
    rw [Function.update_of_ne (by omega)]
    exact h (p + 1)
  have hfirst := bigStep_clear (countsDown_byte (h p)) i o
  have hsecond := bigStep_clear (countsDown_byte hnext) i o
  refine ⟨_, bigStep_append hfirst (.cmd (i := .inc_ptr) rfl hsecond), ?_, ?_⟩
  · exact (Function.update_of_ne (by omega) _ _).trans (Function.update_self _ _ _)
  · exact Function.update_self _ _ _

/-- A byte counts down from `255`, but not from `257`, which is not a byte. -/
example : Cells.byte.CountsDown 255 ∧ ¬ Cells.byte.CountsDown 257 :=
  ⟨countsDown_byte (by omega), fun h => absurd (h 256 (by omega)) (by decide)⟩

end LeanBF.Tests
