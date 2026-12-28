/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.EvalWith
import LeanBF.Theory.Unary.Computes

/-!
# Evaluation Tests

The evaluator for any cells, at each kind of cell.
-/

namespace LeanBF.Tests

open LeanBF

example : Partrec₂ (evalWith .unbounded) := evalWith_partrec isPrimrec_unbounded
example : Partrec₂ (evalWith .byte) := evalWith_partrec isPrimrec_byte
example : Partrec₂ (evalWith .bit) := evalWith_partrec isPrimrec_bit

/-- A program has at most one output. -/
example (cells : Cells) (p : Program) (l a b : List Nat) (ha : a ∈ evalWith cells p l)
    (hb : b ∈ evalWith cells p l) : a = b := Part.mem_unique ha hb

/-- The empty program halts with no output. -/
example : [] ∈ evalWith .byte [] [7] := (mem_evalWith_iff _ _ _ _).mpr ⟨_, .halt _, rfl⟩

end LeanBF.Tests
