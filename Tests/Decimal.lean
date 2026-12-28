/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.ReadDecimal
import LeanBF.Theory.Render

/-!
# Decimal and Source Tests

Numbers as text, and programs as source.
-/

namespace LeanBF.Tests

open LeanBF

example : decimalDigits 0 = [0] := by decide +kernel
example : decimalDigits 1204 = [4, 0, 2, 1] := by decide +kernel
example : decimalValue 0 [1, 2, 0, 4] = 1204 := rfl

/-- The text of `42` is the characters `4` and `2`. -/
example : decimalText 42 = [52, 50] := by
  rw [decimalText_eq]
  decide +kernel

/-- Reading leaves the number in the cell, with bytes. -/
example (left : Int → Nat) : BigStep .byte readDecimal
    ⟨0 + (0 : Nat), row left 0 [0, 0, 0, 0], decimalText 255 ++ [10, 7], []⟩
    ⟨0 + (0 : Nat), row left 0 [255, 0, 0, 0], [7], []⟩ :=
  bigStep_readDecimal exactTo_byte (by omega) [] (Or.inr ⟨[7], rfl⟩) 255 (Nat.le_refl _)

example : render [.loop [.dec_val, .inc_ptr], .write] = "[->].".toList := by decide
example (p : Program) : parse (sourceOf p) = p := parse_sourceOf p

/-- Comments are lost, so a source is not always what its program renders to. -/
example : sourceOf (parse "a+b") ≠ "a+b" := by decide

end LeanBF.Tests
