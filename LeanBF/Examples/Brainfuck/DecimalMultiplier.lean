/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Examples.Brainfuck.Calculator
import LeanBF.Examples.Brainfuck.Multiplier

/-!
# Decimal Multiplier

A program that reads two numbers in decimal, one on each line, and writes their
product in decimal. Given `12` and `34` it writes `408`. It is made of parts that
are already verified: the reader and printer of `Examples.calculator`, and the
loop of `Examples.multiplier`.

Any size of number works with unbounded cells. With bytes the numbers and their
product must be at most `255`.

## Main definitions

* `decimalMultiplier`: The program.
* `decimalMultiplierSource`: Its source.

## Theorems

* `parse_decimalMultiplier`: The program is what its source parses to.
* `bigStep_decimalMultiplier`: It writes the product, for cells exact up to it.
* `decimalMultiplier_runs`: With unbounded cells it multiplies any two numbers.
* `decimalMultiplier_runs_byte`: With bytes it multiplies up to `255`.
* `decimalMultiplier_output`: It writes nothing else.
-/

namespace LeanBF.Examples

open LeanBF
open LeanBF.Compiler (movePtr clearHere)

/-- Read two numbers, multiply them, clear the second and print the product. -/
def decimalMultiplier : Program :=
  readDecimal ++ (movePtr 0 1 ++ (readDecimal ++ (movePtr 1 0 ++
    ([.loop ([.dec_val] ++ multiplyRound)] ++ (movePtr 0 1 ++ (clearHere ++
      (movePtr 1 2 ++ printDecimal)))))))

/-- The source of the decimal multiplier. -/
def decimalMultiplierSource : String :=
  readSource ++ ">" ++ readSource ++ "<[->[->+>+<<]>>[-<<+>>]<<<]>[-]>" ++ splitSource ++
    "[" ++ splitSource ++ "]<[" ++ "+++++++++++++++++++++++++++++++++++++++++++++++.<]"

/-- The program is what its source parses to. -/
theorem parse_decimalMultiplier : parse decimalMultiplierSource = decimalMultiplier := by
  refine parse_of_toList ?_
  unfold decimalMultiplierSource decimalMultiplier printDecimal
  rw [String.toList_append, String.toList_append, String.toList_append, String.toList_append,
    String.toList_append, String.toList_append, String.toList_append, String.toList_append,
    toList_readSource, toList_splitSource]
  repeat rw [render_append]
  rw [render_loop splitDigit]
  rw [show ("[" : String).toList = ['['] from rfl]
  repeat rw [List.append_assoc]
  rfl

/-- The decimal multiplier writes the product of two numbers given a line each, for
    any cells exact up to the numbers and the product. The last newline may be left
    out. -/
theorem bigStep_decimalMultiplier {cells : Cells} {bound : Nat} (hc : cells.ExactTo bound)
    (hb : 58 ≤ bound) (a b : Nat) (ha : a ≤ bound) (hb' : b ≤ bound) (hab : a * b ≤ bound)
    {rest : List Nat} (hrest : rest = [] ∨ ∃ r, rest = 10 :: r) :
    ∃ t, BigStep cells decimalMultiplier
      { State.mkEmpty with input := decimalText a ++ 10 :: (decimalText b ++ rest) } t ∧
        t.output.reverse = decimalText (a * b) := by
  let left : Int → Nat := fun _ => 0
  have hstart : (⟨0 + (0 : Nat), row left 0 [0, 0, 0, 0],
      decimalText a ++ 10 :: (decimalText b ++ rest), []⟩ : State) =
        { State.mkEmpty with input := decimalText a ++ 10 :: (decimalText b ++ rest) } :=
    State.ext rfl (row_blank 0 4) rfl rfl
  have hup : ∀ n ≤ bound, cells.incr^[n] 0 = n := fun n hn =>
    (hc.iterate_incr 0 n (by omega)).trans (Nat.zero_add n)
  have hfirst := bigStep_readDecimal (left := left) (base := 0) hc hb []
    (Or.inr ⟨decimalText b ++ rest, rfl⟩) a ha
  have hsecond := bigStep_readDecimal (left := Function.update left 0 a) (base := 0 + 1) hc hb []
    hrest b hb'
  rw [← row_shift, ← row_shift] at hsecond
  rw [show row left 0 (a :: [0, 0, 0, 0]) = row left 0 [a, 0, 0, 0] from
    row_append_zero left 0 [a, 0, 0, 0],
    show row left 0 (a :: [b, 0, 0, 0]) = row left 0 [a, b, 0, 0] from
    row_append_zero left 0 [a, b, 0, 0]] at hsecond
  rw [show (0 + 1 : Int) + (0 : Nat) = 0 + (1 : Nat) from rfl] at hsecond
  have hloop := bigStep_multiplyLoop (hc.countsDown ha) (hc.countsDown hb') (hup b hb') left 0
    rest.tail []
  rw [hup _ hab] at hloop
  have hclear := row_clear (left := left) (base := 0) (l := [0, b, a * b, 0]) (n := 1)
    rest.tail [] (Nat.lt_of_sub_eq_succ rfl) (hc.countsDown hb')
  -- The product alone, with empty cells on its left for the digits.
  rcases bigStep_printDecimal (left := left) (base := 2) hc hb rest.tail [] (a * b) hab rfl with
    ⟨l, hprint⟩
  have hrow : row left 0 [0, 0, a * b, 0] = row left 2 [a * b] := by
    have hzero : ∀ j : Int, Function.update left j 0 = left := fun j =>
      Function.update_eq_self_iff.mpr rfl
    rw [row_shift, hzero, row_shift, hzero]
    exact row_append_zero left 2 [a * b]
  rw [← hrow] at hprint
  rw [← hstart]
  refine ⟨_, bigStep_append hfirst <| bigStep_append (row_go _ [] 0 1 rfl) <|
    bigStep_append hsecond <| bigStep_append (row_go _ [] 1 0 rfl) <|
    bigStep_append hloop <| bigStep_append (row_go _ [] 0 1 rfl) <|
    bigStep_append hclear <| bigStep_append (row_go _ [] 1 2 rfl) hprint, ?_⟩
  change ((decimalDigits (a * b)).map (· + 48) ++ []).reverse = _
  rw [List.append_nil, ← decimalText_eq]

/-- With unbounded cells the decimal multiplier multiplies any two numbers. -/
theorem decimalMultiplier_runs (a b : Nat) :
    ∃ t, RunsTo (decimalMultiplier,
        { State.mkEmpty with input := decimalText a ++ 10 :: decimalText b }) t ∧
      t.output.reverse = decimalText (a * b) := by
  rcases bigStep_decimalMultiplier (exactTo_unbounded (a + b + a * b + 58)) (by omega) a b
    (by omega) (by omega) (by omega) (Or.inl rfl) with ⟨t, ht, hout⟩
  rw [List.append_nil] at ht
  exact ⟨t, (runsToWith_unbounded_iff _ _).mp (bigStep_iff_runsToWith.mp ht), hout⟩

/-- With 8-bit cells the decimal multiplier works when the numbers and their product
    fit in a byte. -/
theorem decimalMultiplier_runs_byte (a b : Nat) (ha : a < 256) (hb : b < 256)
    (hab : a * b < 256) :
    ∃ t, RunsToWith .byte (decimalMultiplier,
        { State.mkEmpty with input := decimalText a ++ 10 :: decimalText b }) t ∧
      t.output.reverse = decimalText (a * b) := by
  rcases bigStep_decimalMultiplier exactTo_byte (by omega) a b (by omega) (by omega) (by omega)
    (Or.inl rfl) with ⟨t, ht, hout⟩
  rw [List.append_nil] at ht
  exact ⟨t, bigStep_iff_runsToWith.mp ht, hout⟩

/-- The product is all the decimal multiplier can write. -/
theorem decimalMultiplier_output (a b : Nat) (t : State)
    (h : RunsTo (decimalMultiplier,
      { State.mkEmpty with input := decimalText a ++ 10 :: decimalText b }) t) :
    t.output.reverse = decimalText (a * b) := by
  rcases decimalMultiplier_runs a b with ⟨t', ht', hout⟩
  rw [runsTo_deterministic _ _ _ h ht']
  exact hout

end LeanBF.Examples
