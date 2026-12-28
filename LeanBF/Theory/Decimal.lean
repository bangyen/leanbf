/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import Batteries.Data.Nat.Digits
import LeanBF.Theory.Row
import Mathlib.Data.List.Induction
import Mathlib.Data.Nat.Digits.Defs

/-!
# Printing in Decimal

A block that writes the number in the current cell as ordinary digits. It
works for any cells that are exact up to the number, and up to `58`, the
largest value it uses itself (one more than the character `9`). That includes
bytes.

`splitDigit` divides by ten. It counts the number down while a second cell
counts from `10` to `1` and starts again, and a third counts the times it
starts again. What is left is the last digit, stored as one more than itself
so that it is never zero, and the number without its last digit in the next
cell. Repeating that lays the digits out from right to left, and since none of
them is stored as zero, a loop can walk back over them and write each.

## Main definitions

* `decimalDigits`: The decimal digits of a number, last digit first.
* `decimalText`: The text of a number, as character codes.
* `tensRound`: One step of the count from `10` to `1`.
* `splitDigit`: Split the last digit off a number.
* `writeDigit`: Write a stored digit and move left.
* `printDecimal`: Write the current cell in decimal.

## Theorems

* `decimalDigits_eq`: They are Mathlib's `Nat.digits`, apart from zero.
* `decimalDigits_lt`: Every digit is below ten.
* `decimalDigits_value`: The digits stand for the number.
* `decimalText_eq`: The text is the digits in order.
* `bigStep_tensRound`: What a step of the count does.
* `bigStep_splitDigit`: The last digit and the rest.
* `bigStep_splitAll`: Every digit laid out.
* `bigStep_writeDigits`: Every digit written.
* `bigStep_printDecimal`: The block writes the digits of the number.
-/

namespace LeanBF

open Compiler (movePtr)
open Function (update)

/-- The decimal digits of `n`, last digit first. Zero has the one digit `0`. -/
def decimalDigits (n : Nat) : List Nat :=
  n % 10 :: if _h : n / 10 = 0 then [] else decimalDigits (n / 10)
decreasing_by omega

/-- For a positive number these are Mathlib's digits. -/
theorem decimalDigits_eq (n : Nat) (hn : n ≠ 0) : decimalDigits n = Nat.digits 10 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rw [decimalDigits, Nat.digits_def' (by omega) (by omega)]
      by_cases h : n / 10 = 0
      · rw [dif_pos h, h, Nat.digits_zero]
      · rw [dif_neg h, ih _ (by omega) h]

/-- Every digit is below ten. -/
theorem decimalDigits_lt (n : Nat) : ∀ d ∈ decimalDigits n, d < 10 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro d hd
      rw [decimalDigits] at hd
      by_cases h : n / 10 = 0
      · rw [dif_pos h, List.mem_singleton] at hd
        omega
      · rw [dif_neg h, List.mem_cons] at hd
        rcases hd with hd | hd
        · omega
        · exact ih _ (by omega) d hd

/-- The digits stand for the number. -/
theorem decimalDigits_value (n : Nat) :
    (decimalDigits n).foldr (fun d v => d + 10 * v) 0 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rw [decimalDigits, List.foldr_cons]
      by_cases h : n / 10 = 0
      · rw [dif_pos h, List.foldr_nil]
        omega
      · rw [dif_neg h, ih _ (by omega)]
        omega

/-- The text of `n` in decimal, as character codes. -/
def decimalText (n : Nat) : List Nat := (toString n).toList.map Char.toNat

/-- The text is the digits, most significant first, as characters. -/
theorem decimalText_eq (n : Nat) :
    decimalText n = ((decimalDigits n).map (· + 48)).reverse := by
  have hchar : ∀ d < 10, d.digitChar.toNat = d + 48 := by decide
  change (String.ofList (Nat.toDigits 10 n)).toList.map Char.toNat = _
  rw [String.toList_ofList]
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rw [decimalDigits]
      by_cases h : n / 10 = 0
      · rw [dif_pos h, Nat.toDigits_of_lt_base (by omega), List.map_singleton,
          hchar n (by omega), show n % 10 = n by omega]
        rfl
      · rw [dif_neg h, List.map_cons, List.reverse_cons, ← ih _ (by omega), ← hchar _ (by omega),
          ← List.map_singleton, ← List.map_append,
          ← Nat.toDigits_of_lt_base (b := 10) (n := n % 10) (by omega),
          Nat.toDigits_append_toDigits (by omega) (by omega) (by omega),
          show 10 * (n / 10) + n % 10 = n by omega]

/-- Count the third cell down by one, and at zero put it back to `10` and add
    one to the second. The three cells after it start and end at zero. -/
def tensRound : Program :=
  movePtr 0 2 ++ ([.dec_val] ++ (copyTo 1 2 ++ (movePtr 2 4 ++ (moveTo (-2) ++
    (movePtr 4 5 ++ ([.inc_val] ++ (movePtr 5 3 ++
      ([.loop (Compiler.clearHere ++ (movePtr 3 5 ++ ([.dec_val] ++ movePtr 5 3)))] ++
        (movePtr 3 5 ++
          ([.loop ([.dec_val] ++ (movePtr 5 1 ++ ([.inc_val] ++ (movePtr 1 2 ++
            (List.replicate 10 .inc_val ++ movePtr 2 5)))))] ++ movePtr 5 0))))))))))

/-- Split the number in the current cell into its last digit, plus one, and
    the number without it in the next cell, where the pointer ends. The five
    cells after the number start at zero. -/
def splitDigit : Program :=
  movePtr 0 2 ++ (List.replicate 10 .inc_val ++ (movePtr 2 0 ++
    ([.loop ([.dec_val] ++ tensRound)] ++ (List.replicate 11 .inc_val ++ (movePtr 0 2 ++
      ([.loop ([.dec_val] ++ (movePtr 2 0 ++ ([.dec_val] ++ movePtr 0 2)))] ++
        movePtr 2 1))))))

/-- Write a digit stored as one more than itself, and move left. -/
def writeDigit : Program := List.replicate 47 .inc_val ++ ([.write] ++ [.dec_ptr])

/-- Write the current cell in decimal. -/
def printDecimal : Program :=
  (splitDigit ++ [.loop splitDigit]) ++ ([.dec_ptr] ++ [.loop writeDigit])

section Proof

variable {cells : Cells} {bound : Nat} (hc : cells.ExactTo bound) (hb : 58 ≤ bound)
  {left : Int → Nat} {base : Int} (i o : List Nat)

include hc hb

/-- A step of the count from `10` to `1`. -/
theorem bigStep_tensRound (m q e : Nat) (hq : q < bound) (he : e < 10) :
    BigStep cells tensRound ⟨base + (0 : Nat), row left base [m, q, e + 1, 0, 0, 0], i, o⟩
      ⟨base + (0 : Nat), row left base (if e = 0 then [m, q + 1, 10, 0, 0, 0]
        else [m, q, e, 0, 0, 0]), i, o⟩ := by
  have h1 : cells.incr 0 = 1 := hc.incr_eq 0 (by omega)
  have h0 : cells.decr 1 = 0 := hc.decr_eq 0 (by omega)
  have hup : cells.incr^[e] 0 = e :=
    (hc.iterate_incr 0 e (by omega)).trans (Nat.zero_add e)
  have hdown : cells.CountsDown e := hc.countsDown (by omega)
  -- Up to the flag, both cases are the same.
  refine bigStep_append (row_go i o 0 2 rfl) <|
    bigStep_append (row_dec (l := [m, q, e + 1, 0, 0, 0]) (n := 2) i o
      (Nat.lt_of_sub_eq_succ rfl) (hc.decr_eq e (by omega))) <|
    bigStep_append (row_copyTo (l := [m, q, e, 0, 0, 0]) (n := 2) (m := 3) (k := 4) i o rfl rfl
      (by omega) (by omega) (by omega) (Nat.lt_of_sub_eq_succ rfl) (Nat.lt_of_sub_eq_succ rfl)
      (Nat.lt_of_sub_eq_succ rfl) hdown hup hup) <|
    bigStep_append (row_go i o 2 4 rfl) <|
    bigStep_append (row_moveTo (l := [m, q, 0, e, e, 0]) (n := 4) (m := 2) i o rfl (by omega)
      (Nat.lt_of_sub_eq_succ rfl) (Nat.lt_of_sub_eq_succ rfl) hdown hup) <|
    bigStep_append (row_go i o 4 5 rfl) <|
    bigStep_append (row_inc (l := [m, q, e, e, 0, 0]) (n := 5) i o
      (Nat.lt_of_sub_eq_succ rfl) h1) <|
    bigStep_append (row_go i o 5 3 rfl) ?_
  change BigStep cells _ ⟨base + (3 : Nat), row left base [m, q, e, e, 0, 1], i, o⟩ _
  by_cases he0 : e = 0
  · subst he0
    rw [if_pos rfl]
    refine bigStep_append (row_loop_zero (l := [m, q, 0, 0, 0, 1]) i o 3 rfl) <|
      bigStep_append (row_go i o 3 5 rfl) <|
      bigStep_append (row_loop_once (l := [m, q, 0, 0, 0, 1]) (l' := [m, q + 1, 10, 0, 0, 0])
        i o 5 Nat.one_ne_zero ?_ rfl) (row_go i o 5 0 rfl)
    exact bigStep_append (row_dec (l := [m, q, 0, 0, 0, 1]) (n := 5) i o
        (Nat.lt_of_sub_eq_succ rfl) h0) <|
      bigStep_append (row_go i o 5 1 rfl) <|
      bigStep_append (row_inc (l := [m, q, 0, 0, 0, 0]) (n := 1) i o
        (Nat.lt_of_sub_eq_succ rfl) (hc.incr_eq q hq)) <|
      bigStep_append (row_go i o 1 2 rfl) <|
      bigStep_append (row_incs (l := [m, q + 1, 0, 0, 0, 0]) (n := 2) i o hc
        (Nat.lt_of_sub_eq_succ rfl) 10 (show 0 + 10 ≤ bound by omega)) (row_go i o 2 5 rfl)
  · rw [if_neg he0]
    refine bigStep_append (row_loop_once (l := [m, q, e, e, 0, 1]) (l' := [m, q, e, 0, 0, 0])
        i o 3 he0 ?_ rfl) <|
      bigStep_append (row_go i o 3 5 rfl) <|
      bigStep_append (row_loop_zero (l := [m, q, e, 0, 0, 0]) i o 5 rfl) (row_go i o 5 0 rfl)
    exact bigStep_append (row_clear (l := [m, q, e, e, 0, 1]) (n := 3) i o
        (Nat.lt_of_sub_eq_succ rfl) hdown) <|
      bigStep_append (row_go i o 3 5 rfl) <|
      bigStep_append (row_dec (l := [m, q, e, 0, 0, 1]) (n := 5) i o
        (Nat.lt_of_sub_eq_succ rfl) h0) (row_go i o 5 3 rfl)

/-- `splitDigit` leaves the last digit, plus one, and the rest of the
    number. -/
theorem bigStep_splitDigit (n : Nat) (hn : n ≤ bound) :
    BigStep cells splitDigit ⟨base + (0 : Nat), row left base [n, 0, 0, 0, 0, 0], i, o⟩
      ⟨base + (1 : Nat), row left base [n % 10 + 1, n / 10, 0, 0, 0, 0], i, o⟩ := by
  -- With `m` to go, `n - m` have been counted.
  have hcount := row_countLoop (cells := cells) (left := left) (base := base)
    (body := [.dec_val] ++ tensRound) i o 0
    (fun m => [m, (n - m) / 10, 10 - (n - m) % 10, 0, 0, 0]) rfl n fun m hm => by
      refine ⟨Nat.succ_ne_zero m, bigStep_append (row_dec
        (l := [m + 1, (n - (m + 1)) / 10, 10 - (n - (m + 1)) % 10, 0, 0, 0]) (n := 0) i o
        (Nat.succ_pos 5) (hc.decr_eq m (by omega))) ?_⟩
      have h := bigStep_tensRound (left := left) (base := base) hc hb i o m
        ((n - (m + 1)) / 10) (9 - (n - (m + 1)) % 10) (by omega) (by omega)
      rw [show 9 - (n - (m + 1)) % 10 + 1 = 10 - (n - (m + 1)) % 10 by omega] at h
      change BigStep cells tensRound _ ⟨base + (0 : Nat),
        row left base [m, (n - m) / 10, 10 - (n - m) % 10, 0, 0, 0], i, o⟩
      by_cases h9 : 9 - (n - (m + 1)) % 10 = 0
      · rw [if_pos h9, show (n - (m + 1)) / 10 + 1 = (n - m) / 10 by omega] at h
        rwa [show 10 - (n - m) % 10 = 10 by omega]
      · rw [if_neg h9, show (n - (m + 1)) / 10 = (n - m) / 10 by omega,
          show 9 - (n - (m + 1)) % 10 = 10 - (n - m) % 10 by omega] at h
        rwa [show (n - (m + 1)) / 10 = (n - m) / 10 by omega]
  change BigStep cells _ ⟨base + (0 : Nat),
    row left base [n, (n - n) / 10, 10 - (n - n) % 10, 0, 0, 0], i, o⟩ _ at hcount
  rw [Nat.sub_self] at hcount
  -- Then `11` less what is left of the ten is the digit, plus one.
  have hdigit := row_countLoop (cells := cells) (left := left) (base := base)
    (body := [.dec_val] ++ (movePtr 2 0 ++ ([.dec_val] ++ movePtr 0 2))) i o 2
    (fun m => [n % 10 + 1 + m, n / 10, m, 0, 0, 0]) rfl (10 - n % 10) fun m hm =>
      ⟨Nat.succ_ne_zero m,
        bigStep_append (row_dec (l := [n % 10 + 1 + (m + 1), n / 10, m + 1, 0, 0, 0]) (n := 2)
          i o (Nat.lt_of_sub_eq_succ rfl) (hc.decr_eq m (by omega))) <|
        bigStep_append (row_go i o 2 0 rfl) <|
        bigStep_append (row_dec (l := [n % 10 + 1 + (m + 1), n / 10, m, 0, 0, 0]) (n := 0)
          i o (Nat.succ_pos 5) (hc.decr_eq (n % 10 + 1 + m) (by omega))) (row_go i o 0 2 rfl)⟩
  change BigStep cells _ ⟨base + (2 : Nat),
    row left base [n % 10 + 1 + (10 - n % 10), n / 10, 10 - n % 10, 0, 0, 0], i, o⟩ _ at hdigit
  rw [show n % 10 + 1 + (10 - n % 10) = 11 by omega] at hdigit
  exact bigStep_append (row_go i o 0 2 rfl) <|
    bigStep_append (row_incs (l := [n, 0, 0, 0, 0, 0]) (n := 2) i o hc
      (Nat.lt_of_sub_eq_succ rfl) 10 (show 0 + 10 ≤ bound by omega)) <|
    bigStep_append (row_go i o 2 0 rfl) <| bigStep_append hcount <|
    bigStep_append (row_incs (l := [0, n / 10, 10 - n % 10, 0, 0, 0]) (n := 0) i o hc
      (Nat.succ_pos 5) 11 (show 0 + 11 ≤ bound by omega)) <|
    bigStep_append (row_go i o 0 2 rfl) <| bigStep_append hdigit (row_go i o 2 1 rfl)

/-- Repeating `splitDigit` lays every digit out, each plus one, and leaves the
    pointer just after them. -/
theorem bigStep_splitAll (n : Nat) (hn : n ≤ bound) : ∀ (left : Int → Nat) (base : Int),
    BigStep cells (splitDigit ++ [.loop splitDigit]) ⟨base, row left base [n], i, o⟩
      ⟨base + (decimalDigits n).length,
        row left base ((decimalDigits n).map (· + 1)), i, o⟩ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro left base
      have hzeros : ∀ (left : Int → Nat) (base : Int) (a : Nat),
          row left base [a, 0, 0, 0, 0, 0] = row left base [a] :=
        fun left base a => row_append_zeros left base [a] 5
      have hsplit := bigStep_splitDigit (left := left) (base := base) hc hb i o n hn
      rw [hzeros, show base + ((0 : Nat) : Int) = base by omega,
        show base + ((1 : Nat) : Int) = base + 1 by omega,
        row_shift left base [n / 10, 0, 0, 0, 0]] at hsplit
      rw [show row (update left base (n % 10 + 1)) (base + 1) [n / 10, 0, 0, 0, 0] =
        row (update left base (n % 10 + 1)) (base + 1) [n / 10] from
          row_append_zeros _ _ [n / 10] 4] at hsplit
      refine bigStep_append hsplit ?_
      have hcell : row (update left base (n % 10 + 1)) (base + 1) [n / 10] (base + 1) =
          n / 10 := by
        have h := row_apply (update left base (n % 10 + 1)) (base + 1) [n / 10] 0
        rwa [show base + 1 + ((0 : Nat) : Int) = base + 1 by omega] at h
      rw [decimalDigits, List.length_cons, List.map_cons, row_shift left base _ (n % 10 + 1)]
      by_cases h : n / 10 = 0
      · rw [dif_pos h, h, show [0] = [] ++ [0] from rfl, row_append_zero]
        refine .skip ?_ (.nil _)
        change row _ _ [] (base + 1) = 0
        rw [← row_append_zero]
        rwa [h] at hcell
      · rw [dif_neg h, show base + (((decimalDigits (n / 10)).length + 1 : Nat) : Int) =
          base + 1 + (decimalDigits (n / 10)).length by omega]
        rcases bigStep_append_inv (ih (n / 10) (by omega) (by omega)
          (update left base (n % 10 + 1)) (base + 1)) _ _ rfl with ⟨u, hbody, hloop⟩
        exact .again (fun h0 => h (hcell.symm.trans h0)) hbody hloop

/-- Walking left over stored digits writes them, leaving cells before the row
    alone. -/
theorem bigStep_writeDigits (hleft : left (base - 1) = 0) (ds : List Nat) :
    (∀ d ∈ ds, d < 10) → ∀ (junk o : List Nat), ∃ l,
      BigStep cells [.loop writeDigit]
        ⟨base + ds.length - 1, row left base (ds.map (· + 1) ++ junk), i, o⟩
        ⟨base - 1, row left base l, i, ds.map (· + 48) ++ o⟩ := by
  induction ds using List.reverseRecOn with
  | nil =>
      intro _ junk o
      refine ⟨junk, .skip ?_ ?_⟩
      · change row left base _ (base + ((0 : Nat) : Int) - 1) = 0
        unfold row
        rw [if_pos (by omega), show base + ((0 : Nat) : Int) - 1 = base - 1 by omega, hleft]
      · change BigStep cells [] ⟨base + ((0 : Nat) : Int) - 1, _, i, o⟩ _
        rw [show base + ((0 : Nat) : Int) - 1 = base - 1 by omega]
        exact .nil _
  | append_singleton ds d ih =>
      intro hds junk o
      have hd : d < 10 := hds d (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      rcases ih (fun x hx => hds x (List.mem_append_left _ hx)) ((d + 48) :: junk) ((d + 48) :: o)
        with ⟨l, hl⟩
      refine ⟨l, ?_⟩
      have hlen : (ds.map (· + 1)).length = ds.length := List.length_map _
      have hget : ∀ v, (ds.map (· + 1) ++ v :: junk).getD ds.length 0 = v := fun v => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
          Nat.sub_self]
        rfl
      have hset : ∀ v w, (ds.map (· + 1) ++ v :: junk).set ds.length w =
          ds.map (· + 1) ++ w :: junk := fun v w => by
        rw [List.set_append_right _ _ (by omega), hlen, Nat.sub_self]
        rfl
      have hbound : ds.length < (ds.map (· + 1) ++ (d + 1) :: junk).length := by
        rw [List.length_append, List.length_cons]
        omega
      have hincs := row_incs (left := left) (base := base) i o hc hbound 47
        (by rw [hget]; omega)
      rw [hget, hset, show d + 1 + 47 = d + 48 by omega] at hincs
      have hwrite := row_write (cells := cells) (left := left) (base := base)
        (l := ds.map (· + 1) ++ (d + 48) :: junk) i o ds.length
      rw [hget] at hwrite
      rw [List.map_append, List.map_append, List.append_assoc, List.append_assoc,
        List.length_append, List.length_singleton,
        show base + ((ds.length + 1 : Nat) : Int) - 1 = base + ds.length by omega]
      refine .again ?_ (bigStep_append hincs (bigStep_append hwrite (.cmd rfl (.nil _)))) hl
      change row left base (ds.map (· + 1) ++ (d + 1) :: junk) (base + ds.length) ≠ 0
      rw [row_apply, hget]
      exact Nat.succ_ne_zero d

/-- `printDecimal` writes the current cell in decimal, most significant digit
    first, and stops one cell to the left. That cell must be zero, and nothing
    from there on to the left changes. -/
theorem bigStep_printDecimal (n : Nat) (hn : n ≤ bound) (hleft : left (base - 1) = 0) :
    ∃ l, BigStep cells printDecimal ⟨base, row left base [n], i, o⟩
      ⟨base - 1, row left base l, i, (decimalDigits n).map (· + 48) ++ o⟩ := by
  rcases bigStep_writeDigits (left := left) (base := base) hc hb i hleft (decimalDigits n)
    (decimalDigits_lt n) [] o with ⟨l, hl⟩
  rw [List.append_nil] at hl
  exact ⟨l, bigStep_append (bigStep_splitAll hc hb i o n hn left base)
    (bigStep_append (p := [.dec_ptr]) (.cmd rfl (.nil _)) hl)⟩

end Proof

end LeanBF
