/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Row

/-!
# Row Tests

Working on a row of cells a program lays out, and what counts as exact cells.
-/

namespace LeanBF.Tests

open LeanBF

/-- `>+<` adds one to the second of two cells, with bytes. -/
example (left : Int → Nat) (i o : List Nat) :
    BigStep .byte [.inc_ptr, .inc_val, .dec_ptr] ⟨0 + (0 : Nat), row left 0 [3, 4], i, o⟩
      ⟨0 + (0 : Nat), row left 0 [3, 5], i, o⟩ :=
  bigStep_append (row_go i o 0 1 rfl) <|
    bigStep_append (row_inc (l := [3, 4]) (n := 1) i o (Nat.lt_succ_self 1)
      (exactTo_byte.incr_eq 4 (by omega))) (row_go i o 1 0 rfl)

/-- Bytes are exact up to `255` and no further. -/
example : Cells.byte.ExactTo 255 ∧ ¬ Cells.byte.ExactTo 256 :=
  ⟨exactTo_byte, fun h => absurd (h.incr_eq 255 (by omega)) (by decide)⟩

end LeanBF.Tests
