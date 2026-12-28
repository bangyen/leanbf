/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.Cells
import LeanBF.Theory.Determinism
import LeanBF.Theory.ReadDecimal
import LeanBF.Theory.Render

/-!
# Calculator

A program that reads two numbers in decimal, one on each line, and writes
their sum in decimal. Given `12` and `34` it writes `46`. It is five blocks:
read, read, move, and print, with a step along the tape between them.

What it takes and gives is stated with `decimalText`, which is Lean's own
`toString`. Any size of number works with unbounded cells. With bytes the sum
must be at most `255`, since it is held in one cell.

## Main definitions

* `calculator`: The program.
* `readSource`: The source of `readDecimal`.
* `splitSource`: The source of `splitDigit`.
* `calculatorSource`: The source of the calculator.

## Theorems

* `toList_readSource`: `readSource` spells `readDecimal`.
* `toList_splitSource`: `splitSource` spells `splitDigit`.
* `parse_calculator`: The program is what its source parses to.
* `bigStep_calculator`: It writes the sum, for cells exact up to the sum.
* `calculator_runs`: With unbounded cells it adds any two numbers.
* `calculator_runs_byte`: With bytes it adds up to `255`.
* `calculator_output`: It writes nothing else.
-/

namespace LeanBF.Examples

open LeanBF
open LeanBF.Compiler (movePtr)

/-- Read two numbers, add them and print the sum. -/
def calculator : Program :=
  readDecimal ++ (movePtr 0 1 ++ (readDecimal ++ (moveTo (-1) ++
    (movePtr 1 0 ++ printDecimal))))

/-- The source of `readDecimal`. -/
def readSource : String :=
  ">>+[-<,[----------[--------------------------------------<[->>>++++++++++<<<]" ++
    ">>>[-<<<+>>>]<<[-<+>]>+<]]>]<<"

/-- The source of `splitDigit`. -/
def splitSource : String :=
  ">>++++++++++<<[->>-[->+>+<<]>>[-<<+>>]>+<<[[-]>>-<<]>>[-<<<<+>++++++++++>>>]<<<<<]" ++
    "+++++++++++>>[-<<->>]<"

/-- The source of the calculator. -/
def calculatorSource : String :=
  readSource ++ ">" ++ readSource ++ "[-<+>]<" ++ splitSource ++ "[" ++ splitSource ++ "]<[" ++
    "+++++++++++++++++++++++++++++++++++++++++++++++.<]"

/-- `readSource` spells `readDecimal`. -/
theorem toList_readSource : readSource.toList = render readDecimal := by
  decide +kernel

/-- `splitSource` spells `splitDigit`. -/
theorem toList_splitSource : splitSource.toList = render splitDigit := by
  decide +kernel

/-- The program is what its source parses to. -/
theorem parse_calculator : parse calculatorSource = calculator := by
  refine parse_of_toList ?_
  unfold calculatorSource calculator printDecimal
  rw [String.toList_append, String.toList_append, String.toList_append, String.toList_append,
    String.toList_append, String.toList_append, String.toList_append, String.toList_append,
    toList_readSource, toList_splitSource]
  repeat rw [render_append]
  rw [render_loop]
  rw [show ("[" : String).toList = ['['] from rfl]
  repeat rw [List.append_assoc]
  rfl

/-- The calculator writes the sum of two numbers given a line each, for any
    cells exact up to the sum. The last newline may be left out. -/
theorem bigStep_calculator {cells : Cells} {bound : Nat} (hc : cells.ExactTo bound)
    (hb : 58 ≤ bound) (a b : Nat) (hab : a + b ≤ bound) {rest : List Nat}
    (hrest : rest = [] ∨ ∃ r, rest = 10 :: r) :
    ∃ t, BigStep cells calculator
      { State.mkEmpty with input := decimalText a ++ 10 :: (decimalText b ++ rest) } t ∧
        t.output.reverse = decimalText (a + b) := by
  let left : Int → Nat := fun _ => 0
  have hstart : (⟨0 + (0 : Nat), row left 0 [0, 0, 0, 0],
      decimalText a ++ 10 :: (decimalText b ++ rest), []⟩ : State) =
        { State.mkEmpty with input := decimalText a ++ 10 :: (decimalText b ++ rest) } :=
    State.ext rfl (row_blank 0 4) rfl rfl
  have hfirst := bigStep_readDecimal (left := left) (base := 0) hc hb []
    (Or.inr ⟨decimalText b ++ rest, rfl⟩) a (by omega)
  have hsecond := bigStep_readDecimal (left := Function.update left 0 a) (base := 0 + 1) hc hb []
    hrest b (by omega)
  -- Both numbers and the spare cells, as one row.
  have hrow : row left 0 [a, 0, 0, 0] = row (Function.update left 0 a) (0 + 1) [0, 0, 0, 0] :=
    (row_append_zero left 0 [a, 0, 0, 0]).symm.trans (row_shift left 0 [0, 0, 0, 0] a)
  rw [← row_shift, ← row_shift] at hsecond
  rw [show row left 0 (a :: [0, 0, 0, 0]) = row left 0 [a, 0, 0, 0] from
    row_append_zero left 0 [a, 0, 0, 0]] at hsecond
  have hmove := row_moveTo (cells := cells) (left := left) (base := 0) (l := [a, b, 0, 0, 0])
    (n := 1) (m := 0) (d := -1) (x := a + b) rest.tail [] rfl (by omega)
    (Nat.lt_of_sub_eq_succ rfl) (Nat.succ_pos 4) (hc.countsDown (show b ≤ bound by omega))
    (hc.iterate_incr a b hab)
  rcases bigStep_printDecimal (left := left) (base := 0) hc hb rest.tail [] (a + b) hab rfl with
    ⟨l, hprint⟩
  rw [← row_append_zeros left 0 [a + b] 4] at hprint
  rw [← hstart]
  refine ⟨_, bigStep_append hfirst <| bigStep_append (row_go _ [] 0 1 rfl) <|
    bigStep_append hsecond <| bigStep_append hmove <|
    bigStep_append (row_go _ [] 1 0 rfl) hprint, ?_⟩
  change ((decimalDigits (a + b)).map (· + 48) ++ []).reverse = _
  rw [List.append_nil, ← decimalText_eq]

/-- With unbounded cells the calculator adds any two numbers. -/
theorem calculator_runs (a b : Nat) :
    ∃ t, RunsTo (calculator,
        { State.mkEmpty with input := decimalText a ++ 10 :: decimalText b }) t ∧
      t.output.reverse = decimalText (a + b) := by
  rcases bigStep_calculator (exactTo_unbounded (a + b + 58)) (by omega) a b (by omega)
    (Or.inl rfl) with ⟨t, ht, hout⟩
  rw [List.append_nil] at ht
  exact ⟨t, (runsToWith_unbounded_iff _ _).mp (bigStep_iff_runsToWith.mp ht), hout⟩

/-- With 8-bit cells the calculator adds numbers whose sum fits in a byte. -/
theorem calculator_runs_byte (a b : Nat) (hab : a + b < 256) :
    ∃ t, RunsToWith .byte (calculator,
        { State.mkEmpty with input := decimalText a ++ 10 :: decimalText b }) t ∧
      t.output.reverse = decimalText (a + b) := by
  rcases bigStep_calculator exactTo_byte (by omega) a b (by omega) (Or.inl rfl) with
    ⟨t, ht, hout⟩
  rw [List.append_nil] at ht
  exact ⟨t, bigStep_iff_runsToWith.mp ht, hout⟩

/-- The sum is all the calculator can write. -/
theorem calculator_output (a b : Nat) (t : State)
    (h : RunsTo (calculator,
      { State.mkEmpty with input := decimalText a ++ 10 :: decimalText b }) t) :
    t.output.reverse = decimalText (a + b) := by
  rcases calculator_runs a b with ⟨t', ht', hout⟩
  rw [runsTo_deterministic _ _ _ h ht']
  exact hout

end LeanBF.Examples
