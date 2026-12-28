/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Runner
import LeanBF.Theory.Unary

/-!
# Unary Counter Tests

Whole programs from `Core.UnaryCompiler` run with one-bit, 8-bit and unbounded
cells, and the main results re-asserted.

## Main definitions

* `unaryOutput`: What a program writes for a number in unary.
-/

namespace LeanBF.Tests

open LeanBF Unary

/-- What a program writes for `n` in unary, if it halts within `fuel` steps. -/
def unaryOutput (cells : Cells) (fuel n : Nat) (B : Program) : Option (List Nat) :=
  let r := runRounds cells fuel 1 B (FinState.ofInput (List.replicate n 1))
  if r.2.1 = [] then some r.1 else none

/-- A machine that halts at once gives the identity. -/
example : unaryOutput .bit 2000 1 (program []) = some [1] := by decide +kernel
example : unaryOutput .byte 9000 3 (program []) = some [1, 1, 1] := by decide +kernel
example : unaryOutput .unbounded 9000 3 (program []) = some [1, 1, 1] := by decide +kernel

/-- A machine that takes one from `2 ^ 0` twice, first by the branch for a
    nonzero counter and then by the one for zero, and leaves `2 ^ 0`. -/
example : unaryOutput .bit 9000 0 (program [.jzdec1 1 0, .inc1 2]) = some [] := by
  decide +kernel

/-- A machine that loops for ever is still running. -/
example : unaryOutput .bit 9000 0 (program [.inc2 1, .jzdec2 0 0]) = none := by
  decide +kernel

/-- One program per function serves bits, bytes and natural numbers. -/
example {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ B, ComputesUnary .bit B f ∧ ComputesUnary .byte B f ∧ ComputesUnary .unbounded B f :=
  (unary_computes hf).imp fun _ h =>
    ⟨h _ holdsBit_bit, h _ holdsBit_byte, h _ holdsBit_unbounded⟩

/-- Bits and bytes compute the same functions. -/
example (f : Nat →. Nat) :
    (∃ B, ComputesUnary .bit B f) ↔ ∃ B, ComputesUnary .byte B f :=
  (partrec_iff_bit f).symm.trans (partrec_iff_byte f)

/-- Halting is undecidable with 8-bit cells. -/
example : ∃ B : Program,
    ¬ ComputablePred fun n : Nat => ∃ t, RunsToWith .byte (B, initWith n) t :=
  unary_halting_undecidable.imp fun _ h => h _ holdsBit_byte

/-- The digits of `42` are announced one at a time by the remainder modulo
    `13`, and then `12` says there are no more. -/
example : (let q := packDigits (decimalDigits 42)
    [q, q / 11, q / 11 / 11].map fun q => 2 ^ showState q % 13) = [5, 3, 12] := by
  decide +kernel

/-- One program per function reads and writes decimal numbers, with bytes and
    with natural numbers. -/
example {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ B, ComputesDecimal .byte B f ∧ ComputesDecimal .unbounded B f :=
  (decimal_computes hf).imp fun _ h =>
    ⟨h _ 255 exactTo_byte (by omega), h _ 60 (exactTo_unbounded 60) (Nat.le_refl _)⟩

/-- One 8-bit program runs every recursive code, in decimal. -/
example : ∃ B, ComputesDecimal .byte B fun m =>
    Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code m.unpair.1) m.unpair.2 :=
  (partrec_iff_decimal_byte _).mp Register.partrec_evalPacked

/-- No function needs a program of its own to be verified. Here is one for the
    factorial, with bytes and numbers of any size. -/
example : ∃ B : Program, ComputesDecimal .byte B
    fun n => Part.some (n.rec 1 fun k r => (k + 1) * r) := by
  refine (partrec_iff_decimal_byte _).mp (Partrec.nat_iff.mp (Primrec.to_comp ?_).partrec)
  exact Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)

end LeanBF.Tests
