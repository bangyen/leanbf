/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Decimal

/-!
# Reading in Decimal

A block that reads a number written in ordinary digits, up to the end of a
line or of the input. With `Theory.Decimal` this lets a program take and give
numbers as text.

Four cells are used: the number so far, the character just read, a flag saying
whether to read another, and a spare for multiplying by ten. A character is
taken down by `10` and then by `38`, and the loop goes on only if it was still
above zero after the first, so a newline and the end of the input both stop
it.

## Main definitions

* `decimalValue`: The number that digits stand for, after a number so far.
* `takeDigit`: Add a digit to the number so far.
* `readChar`: Read a character and act on it.
* `readDecimal`: Read a number.

## Theorems

* `le_decimalValue`: More digits never make a number smaller.
* `decimalValue_digits`: The digits of a number stand for it.
* `bigStep_takeDigit`: What `takeDigit` does.
* `bigStep_readDigits`: Reading the rest of a number.
* `bigStep_readDecimal`: The block reads a number and the end of its line.
-/

namespace LeanBF

open Compiler (movePtr)

/-- The number that the digits `ds` stand for, most significant first, when
    `v` has been read already. -/
def decimalValue (v : Nat) (ds : List Nat) : Nat := ds.foldl (fun v d => 10 * v + d) v

/-- More digits never make a number smaller. -/
theorem le_decimalValue : ∀ (ds : List Nat) (v : Nat), v ≤ decimalValue v ds
  | [], _ => Nat.le_refl _
  | d :: ds, v => Nat.le_trans (by omega) (le_decimalValue ds (10 * v + d))

/-- The digits of a number stand for it. -/
theorem decimalValue_digits (n : Nat) : decimalValue 0 (decimalDigits n).reverse = n := by
  unfold decimalValue
  rw [List.foldl_reverse]
  refine Eq.trans ?_ (decimalDigits_value n)
  exact congrArg (fun f => List.foldr f 0 (decimalDigits n))
    (funext fun d => funext fun v => Nat.add_comm _ _)

/-- Turn a character less `10` into its digit, put it at the end of the number
    so far, and ask for another. -/
def takeDigit : Program :=
  List.replicate 38 .dec_val ++ (movePtr 1 0 ++
    ([.loop ([.dec_val] ++ (movePtr 0 3 ++ (List.replicate 10 .inc_val ++ movePtr 3 0)))] ++
      (movePtr 0 3 ++ (moveTo (-3) ++ (movePtr 3 1 ++ (moveTo (-1) ++ (movePtr 1 2 ++
        ([.inc_val] ++ movePtr 2 1))))))))

/-- Read a character, and take it as a digit unless it ends the number. -/
def readChar : Program :=
  [.dec_val] ++ (movePtr 2 1 ++ ([.read] ++
    ([.loop (List.replicate 10 .dec_val ++ [.loop takeDigit])] ++ movePtr 1 2)))

/-- Read a number in decimal into the current cell, which starts at zero like
    the three after it. -/
def readDecimal : Program :=
  movePtr 0 2 ++ ([.inc_val] ++ ([.loop readChar] ++ movePtr 2 0))

section Proof

variable {cells : Cells} {bound : Nat} (hc : cells.ExactTo bound) (hb : 58 ≤ bound)
  {left : Int → Nat} {base : Int} (o : List Nat)

include hc hb

/-- `takeDigit` puts a digit at the end of the number so far. -/
theorem bigStep_takeDigit (v d : Nat) (hv : 10 * v + d ≤ bound) (hd : d < 10) (i : List Nat) :
    BigStep cells takeDigit ⟨base + (1 : Nat), row left base [v, d + 38, 0, 0], i, o⟩
      ⟨base + (1 : Nat), row left base [10 * v + d, 0, 1, 0], i, o⟩ := by
  have htimes := row_countLoop (cells := cells) (left := left) (base := base)
    (body := [.dec_val] ++ (movePtr 0 3 ++ (List.replicate 10 .inc_val ++ movePtr 3 0))) i o 0
    (fun m => [m, d, 0, 10 * (v - m)]) rfl v fun m hm => by
      have hincs := row_incs (cells := cells) (left := left) (base := base)
        (l := [m, d, 0, 10 * (v - (m + 1))]) (n := 3) i o hc (Nat.lt_of_sub_eq_succ rfl) 10
        (show 10 * (v - (m + 1)) + 10 ≤ bound by omega)
      change BigStep cells _ _ ⟨_, row left base [m, d, 0, 10 * (v - (m + 1)) + 10], i, o⟩ at hincs
      rw [show 10 * (v - (m + 1)) + 10 = 10 * (v - m) by omega] at hincs
      exact ⟨Nat.succ_ne_zero m, bigStep_append (row_dec
        (l := [m + 1, d, 0, 10 * (v - (m + 1))]) (n := 0) i o (Nat.succ_pos 3)
          (hc.decr_eq m (by omega))) <|
        bigStep_append (row_go i o 0 3 rfl) <| bigStep_append hincs (row_go i o 3 0 rfl)⟩
  change BigStep cells _ ⟨base + (0 : Nat), row left base [v, d, 0, 10 * (v - v)], i, o⟩
    ⟨base + (0 : Nat), row left base [0, d, 0, 10 * v], i, o⟩ at htimes
  rw [Nat.sub_self] at htimes
  exact bigStep_append (row_decs (l := [v, d + 38, 0, 0]) (n := 1) i o hc
      (Nat.lt_of_sub_eq_succ rfl) 38 rfl (by omega)) <|
    bigStep_append (row_go i o 1 0 rfl) <| bigStep_append htimes <|
    bigStep_append (row_go i o 0 3 rfl) <|
    bigStep_append (row_moveTo (l := [0, d, 0, 10 * v]) (n := 3) (m := 0) i o rfl (by omega)
      (Nat.lt_of_sub_eq_succ rfl) (Nat.succ_pos 3) (hc.countsDown (show 10 * v ≤ bound by omega))
      ((hc.iterate_incr 0 (10 * v) (by omega)).trans (Nat.zero_add _))) <|
    bigStep_append (row_go i o 3 1 rfl) <|
    bigStep_append (row_moveTo (l := [10 * v, d, 0, 0]) (n := 1) (m := 0) i o rfl (by omega)
      (Nat.lt_of_sub_eq_succ rfl) (Nat.succ_pos 3) (hc.countsDown (show d ≤ bound by omega))
      (hc.iterate_incr (10 * v) d hv)) <|
    bigStep_append (row_go i o 1 2 rfl) <|
    bigStep_append (row_inc (l := [10 * v + d, 0, 0, 0]) (n := 2) i o
      (Nat.lt_of_sub_eq_succ rfl) (hc.incr_eq 0 (by omega))) (row_go i o 2 1 rfl)

/-- Reading the rest of a number, with `v` read already. `rest` is what
    follows the digits: nothing, or a newline and more. -/
theorem bigStep_readDigits {rest : List Nat} (hrest : rest = [] ∨ ∃ r, rest = 10 :: r) :
    ∀ (ds : List Nat) (v : Nat), (∀ d ∈ ds, d < 10) → decimalValue v ds ≤ bound →
      BigStep cells [.loop readChar]
        ⟨base + (2 : Nat), row left base [v, 0, 1, 0], ds.map (· + 48) ++ rest, o⟩
        ⟨base + (2 : Nat), row left base [decimalValue v ds, 0, 0, 0], rest.tail, o⟩
  | [], v, _, _ => by
      have hflag := fun i => row_dec (cells := cells) (left := left) (base := base)
        (l := [v, 0, 1, 0]) (n := 2) i o (Nat.lt_of_sub_eq_succ rfl) (hc.decr_eq 0 (by omega))
      refine row_loop_once (l := [v, 0, 1, 0]) (l' := [v, 0, 0, 0]) _ _ 2 Nat.one_ne_zero ?_ rfl
      rcases hrest with rfl | ⟨r, rfl⟩
      · exact bigStep_append (hflag _) <| bigStep_append (row_go _ o 2 1 rfl) <|
          bigStep_append (row_read (l := [v, 0, 0, 0]) (n := 1) [] o (Nat.lt_of_sub_eq_succ rfl)
            (hc.store_eq 0 (by omega))) <|
          bigStep_append (row_loop_zero (l := [v, 0, 0, 0]) [] o 1 rfl) (row_go [] o 1 2 rfl)
      · exact bigStep_append (hflag _) <| bigStep_append (row_go _ o 2 1 rfl) <|
          bigStep_append (row_read (l := [v, 0, 0, 0]) (n := 1) (10 :: r) o
            (Nat.lt_of_sub_eq_succ rfl) (hc.store_eq 10 (by omega))) <|
          bigStep_append (row_loop_once (l := [v, 10, 0, 0]) (l' := [v, 0, 0, 0]) r o 1
            (Nat.succ_ne_zero 9) (bigStep_append (row_decs (l := [v, 10, 0, 0]) (n := 1) r o hc
              (Nat.lt_of_sub_eq_succ rfl) 10 rfl (by omega))
              (row_loop_zero (l := [v, 0, 0, 0]) r o 1 rfl)) rfl) (row_go r o 1 2 rfl)
  | d :: ds, v, hds, hv => by
      have hd : d < 10 := hds d (List.mem_cons_self)
      have hle : 10 * v + d ≤ bound := Nat.le_trans (le_decimalValue ds _) hv
      have hdigit := bigStep_takeDigit (left := left) (base := base) hc hb o v d hle hd
        (ds.map (· + 48) ++ rest)
      have hinner : BigStep cells [.loop takeDigit]
          ⟨base + (1 : Nat), row left base [v, d + 38, 0, 0], ds.map (· + 48) ++ rest, o⟩
          ⟨base + (1 : Nat), row left base [10 * v + d, 0, 1, 0], ds.map (· + 48) ++ rest, o⟩ :=
        row_loop_once _ _ 1 (Nat.succ_ne_zero (d + 37)) hdigit rfl
      have hbody : BigStep cells readChar
          ⟨base + (2 : Nat), row left base [v, 0, 1, 0], (d + 48) :: (ds.map (· + 48) ++ rest), o⟩
          ⟨base + (2 : Nat), row left base [10 * v + d, 0, 1, 0], ds.map (· + 48) ++ rest, o⟩ :=
        bigStep_append (row_dec (l := [v, 0, 1, 0]) (n := 2) _ o (Nat.lt_of_sub_eq_succ rfl)
          (hc.decr_eq 0 (by omega))) <|
        bigStep_append (row_go _ o 2 1 rfl) <|
        bigStep_append (row_read (l := [v, 0, 0, 0]) (n := 1)
          ((d + 48) :: (ds.map (· + 48) ++ rest)) o (Nat.lt_of_sub_eq_succ rfl)
          (hc.store_eq (d + 48) (by omega))) <|
        bigStep_append (row_loop_once (l := [v, d + 48, 0, 0]) (l' := [10 * v + d, 0, 1, 0]) _ o 1
          (Nat.succ_ne_zero (d + 47)) (bigStep_append (row_decs (l := [v, d + 48, 0, 0]) (n := 1)
            _ o hc (Nat.lt_of_sub_eq_succ rfl) 10 rfl (by omega)) hinner) rfl)
          (row_go _ o 1 2 rfl)
      refine .again (fun h0 => ?_) hbody (bigStep_readDigits hrest ds (10 * v + d)
        (fun x hx => hds x (List.mem_cons_of_mem d hx)) hv)
      exact Nat.one_ne_zero ((row_apply left base [v, 0, 1, 0] 2).symm.trans h0)

/-- `readDecimal` reads the text of a number, with the newline after it if
    there is one, and leaves the number in the current cell. -/
theorem bigStep_readDecimal {rest : List Nat} (hrest : rest = [] ∨ ∃ r, rest = 10 :: r)
    (n : Nat) (hn : n ≤ bound) :
    BigStep cells readDecimal
      ⟨base + (0 : Nat), row left base [0, 0, 0, 0], decimalText n ++ rest, o⟩
      ⟨base + (0 : Nat), row left base [n, 0, 0, 0], rest.tail, o⟩ := by
  have hdigits := bigStep_readDigits (left := left) (base := base) hc hb o hrest
    (decimalDigits n).reverse 0 (fun d hd => decimalDigits_lt n d (List.mem_reverse.mp hd))
    (by rwa [decimalValue_digits])
  rw [decimalValue_digits, List.map_reverse, ← decimalText_eq] at hdigits
  exact bigStep_append (row_go _ o 0 2 rfl) <|
    bigStep_append (row_inc (l := [0, 0, 0, 0]) (n := 2) _ o (Nat.lt_of_sub_eq_succ rfl)
      (hc.incr_eq 0 (by omega))) <|
    bigStep_append hdigits (row_go _ o 2 0 rfl)

end Proof

end LeanBF
