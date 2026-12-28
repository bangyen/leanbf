/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Blocks
import Mathlib.Data.Int.Basic

/-!
# Rows of Cells

A program usually works in a few cells next to each other. `row left base l`
is a tape described that way: the list `l` from cell `base` on, then zeros, and
`left` on everything before `base`. Changing a cell changes one entry of the
list, so with the list written out, the state after each block of a program
can be read off by computation.

The blocks of `Theory.Blocks` are restated here for rows. Each asks for the
new value `x` of a cell and a proof that it is what the cells compute, so the
caller chooses how the value is written.

## Main definitions

* `Cells.ExactTo`: Arithmetic on the cells is exact up to a bound.
* `row`: A tape with a list of cells written on it.

## Theorems

* `exactTo_unbounded`: Unbounded cells are exact.
* `exactTo_byte`: Bytes are exact up to `255`.
* `countsDown`: Exact cells count down.
* `iterate_incr`: Exact cells add.
* `row_apply`: Reading an entry.
* `update_row`: Writing an entry.
* `row_append_zero`: Zeros at the end change nothing.
* `row_append_zeros`: Nor do any number of them.
* `row_shift`: The first cell can be counted with those before it.
* `row_blank`: The blank tape is a row.
* `row_go`: Moving along a row.
* `row_inc`: `+` on a row.
* `row_dec`: `-` on a row.
* `row_read`: `,` on a row.
* `row_write`: `.` on a row.
* `row_clear`: `[-]` on a row.
* `row_moveTo`: Moving one entry onto another.
* `row_copyTo`: Moving one entry onto two others.
* `row_incs`: Repeated `+` on a row.
* `row_decs`: Repeated `-` on a row.
* `row_loop_zero`: A loop on a zero entry does nothing.
* `row_loop_once`: A loop whose body clears its entry runs once.
* `row_countLoop`: A loop that counts down on a row.
-/

namespace LeanBF

open Compiler (movePtr)
open Function (update)

/-- The cells are exact on numbers up to `bound`: nothing wraps round. -/
structure Cells.ExactTo (cells : Cells) (bound : Nat) : Prop where
  /-- `+` adds one below the bound. -/
  incr_eq : ∀ n < bound, cells.incr n = n + 1
  /-- `-` undoes it. -/
  decr_eq : ∀ n < bound, cells.decr (n + 1) = n
  /-- `,` stores what it is given. -/
  store_eq : ∀ n ≤ bound, cells.store n = n

/-- Unbounded cells are exact, up to any bound. -/
theorem exactTo_unbounded (bound : Nat) : Cells.unbounded.ExactTo bound :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Bytes are exact up to `255`. -/
theorem exactTo_byte : Cells.byte.ExactTo 255 where
  incr_eq n h := by
    change (n + 1) % 256 = n + 1
    omega
  decr_eq n h := by
    change (n + 1 + 255) % 256 = n
    omega
  store_eq n h := Nat.mod_eq_of_lt (by omega)

/-- Exact cells count down. -/
theorem Cells.ExactTo.countsDown {cells : Cells} {bound n : Nat} (h : cells.ExactTo bound)
    (hn : n ≤ bound) : cells.CountsDown n := fun m hm => h.decr_eq m (by omega)

/-- Exact cells add, as long as the sum is within the bound. -/
theorem Cells.ExactTo.iterate_incr {cells : Cells} {bound : Nat} (h : cells.ExactTo bound)
    (m : Nat) :
    ∀ n, m + n ≤ bound → cells.incr^[n] m = m + n
  | 0, _ => rfl
  | n + 1, hn => by
      rw [Function.iterate_succ_apply', Cells.ExactTo.iterate_incr h m n (by omega),
        h.incr_eq _ (by omega), Nat.add_assoc]

/-- The tape with the entries of `l` from cell `base` on, zeros after them,
    and `left` before them. -/
def row (left : Int → Nat) (base : Int) (l : List Nat) : Int → Nat :=
  fun j => if j < base then left j else l.getD (j - base).toNat 0

section Tape

variable (left : Int → Nat) (base : Int) (l : List Nat)

/-- Reading an entry of a row. -/
theorem row_apply (n : Nat) : row left base l (base + n) = l.getD n 0 := by
  unfold row
  rw [if_neg (by omega), show (base + n - base).toNat = n by omega]

/-- Writing an entry of a row. -/
theorem update_row {n : Nat} (hn : n < l.length) (v : Nat) :
    update (row left base l) (base + n) v = row left base (l.set n v) := by
  funext j
  rw [Function.update_apply]
  unfold row
  by_cases hj : j < base
  · rw [if_neg (by omega), if_pos hj, if_pos hj]
  · rw [if_neg hj, if_neg hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_set]
    by_cases h : j = base + n
    · rw [if_pos h, if_pos (by omega), if_pos hn, Option.getD_some]
    · rw [if_neg h, if_neg (by omega)]

/-- Zeros at the end of a row change nothing. -/
theorem row_append_zero : row left base (l ++ [0]) = row left base l := by
  funext j
  unfold row
  by_cases hj : j < base
  · rw [if_pos hj, if_pos hj]
  · rw [if_neg hj, if_neg hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rcases Nat.lt_trichotomy (j - base).toNat l.length with h | h | h
    · rw [List.getElem?_append_left h]
    · rw [h, List.getElem?_concat_length, List.getElem?_eq_none (Nat.le_refl _)]
      rfl
    · rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega),
        List.getElem?_eq_none (by omega)]

/-- Any number of zeros at the end of a row change nothing. -/
theorem row_append_zeros : ∀ k, row left base (l ++ List.replicate k 0) = row left base l
  | 0 => by rw [List.replicate_zero, List.append_nil]
  | k + 1 => by
      rw [List.replicate_succ', ← List.append_assoc, row_append_zero, row_append_zeros k]

/-- The first cell of a row can be counted with the cells before it. -/
theorem row_shift (v : Nat) :
    row left base (v :: l) = row (update left base v) (base + 1) l := by
  funext j
  unfold row
  rw [Function.update_apply]
  by_cases hj : j < base
  · rw [if_pos hj, if_pos (by omega), if_neg (by omega)]
  · rw [if_neg hj]
    by_cases h : j = base
    · rw [if_pos (by omega), if_pos h, show (j - base).toNat = 0 by omega]
      rfl
    · rw [if_neg (by omega), show (j - base).toNat = (j - (base + 1)).toNat + 1 by omega]
      rfl

/-- The blank tape is a row of any number of zeros. -/
theorem row_blank (base : Int) : ∀ n, row (fun _ => 0) base (List.replicate n 0) = fun _ => 0
  | 0 => funext fun _ => ite_self _
  | n + 1 => by rw [List.replicate_succ', row_append_zero, row_blank base n]

end Tape

section Blocks

variable {cells : Cells} {left : Int → Nat} {base : Int} {l : List Nat} (i o : List Nat)

/-- Moving along a row, from entry `n` to entry `m`. -/
theorem row_go (n m : Nat) {a b : Int} (h : (m : Int) - n = b - a) :
    BigStep cells (movePtr a b) ⟨base + n, row left base l, i, o⟩
      ⟨base + m, row left base l, i, o⟩ := by
  have hgo := bigStep_movePtr cells (base + n - a + a) (base + n - a + b) (row left base l) i o
  rwa [movePtr_shift, show base + (n : Int) - a + a = base + n by omega,
    show base + (n : Int) - a + b = base + m by omega] at hgo

/-- `+` on entry `n` of a row. -/
theorem row_inc {n x : Nat} (hn : n < l.length) (hx : cells.incr (l.getD n 0) = x) :
    BigStep cells [.inc_val] ⟨base + n, row left base l, i, o⟩
      ⟨base + n, row left base (l.set n x), i, o⟩ := by
  have h := bigStep_inc cells (base + n) (row left base l) i o
  rwa [row_apply, hx, update_row _ _ _ hn] at h

/-- `-` on entry `n` of a row. -/
theorem row_dec {n x : Nat} (hn : n < l.length) (hx : cells.decr (l.getD n 0) = x) :
    BigStep cells [.dec_val] ⟨base + n, row left base l, i, o⟩
      ⟨base + n, row left base (l.set n x), i, o⟩ := by
  have h := bigStep_dec cells (base + n) (row left base l) i o
  rwa [row_apply, hx, update_row _ _ _ hn] at h

/-- `,` on entry `n` of a row. -/
theorem row_read {n x : Nat} (hn : n < l.length) (hx : cells.store (i.headD 0) = x) :
    BigStep cells [.read] ⟨base + n, row left base l, i, o⟩
      ⟨base + n, row left base (l.set n x), i.tail, o⟩ := by
  have h := bigStep_read cells (base + n) (row left base l) i o
  rwa [hx, update_row _ _ _ hn] at h

/-- `.` on entry `n` of a row. -/
theorem row_write (n : Nat) :
    BigStep cells [.write] ⟨base + n, row left base l, i, o⟩
      ⟨base + n, row left base l, i, l.getD n 0 :: o⟩ := by
  have h := bigStep_write cells (base + n) (row left base l) i o
  rwa [row_apply] at h

/-- `[-]` on entry `n` of a row. -/
theorem row_clear {n : Nat} (hn : n < l.length) (h : cells.CountsDown (l.getD n 0)) :
    BigStep cells Compiler.clearHere ⟨base + n, row left base l, i, o⟩
      ⟨base + n, row left base (l.set n 0), i, o⟩ := by
  have hclear := bigStep_clear (cells := cells) (p := base + n) (T := row left base l)
    (by rwa [row_apply]) i o
  rwa [update_row _ _ _ hn] at hclear

/-- Moving entry `n` of a row onto entry `m`, at distance `d`. -/
theorem row_moveTo {n m x : Nat} {d : Int} (hd : (m : Int) = n + d) (hnm : n ≠ m)
    (hn : n < l.length) (hm : m < l.length) (h : cells.CountsDown (l.getD n 0))
    (hx : cells.incr^[l.getD n 0] (l.getD m 0) = x) :
    BigStep cells (moveTo d) ⟨base + n, row left base l, i, o⟩
      ⟨base + n, row left base ((l.set n 0).set m x), i, o⟩ := by
  have hmove := bigStep_moveTo (cells := cells) (p := base + n) (d := d) (T := row left base l)
    (by omega) (by rwa [row_apply]) i o
  rwa [show base + (n : Int) + d = base + m by omega, row_apply, row_apply, hx,
    update_row _ _ _ hn, update_row _ _ _ (by rwa [List.length_set])] at hmove

/-- Moving entry `n` of a row onto entries `m` and `k`, at distances `d` and
    `e`. -/
theorem row_copyTo {n m k x y : Nat} {d e : Int} (hd : (m : Int) = n + d)
    (he : (k : Int) = n + e) (hnm : n ≠ m) (hnk : n ≠ k) (hmk : m ≠ k) (hn : n < l.length)
    (hm : m < l.length) (hk : k < l.length) (h : cells.CountsDown (l.getD n 0))
    (hx : cells.incr^[l.getD n 0] (l.getD m 0) = x)
    (hy : cells.incr^[l.getD n 0] (l.getD k 0) = y) :
    BigStep cells (copyTo d e) ⟨base + n, row left base l, i, o⟩
      ⟨base + n, row left base (((l.set n 0).set m x).set k y), i, o⟩ := by
  have hcopy := bigStep_copyTo (cells := cells) (p := base + n) (d := d) (e := e)
    (T := row left base l) (by omega) (by omega) (by omega) (by rwa [row_apply]) i o
  rwa [show base + (n : Int) + d = base + m by omega,
    show base + (n : Int) + e = base + k by omega, row_apply, row_apply, row_apply, hx, hy,
    update_row _ _ _ hn, update_row _ _ _ (by rwa [List.length_set]),
    update_row _ _ _ (by rwa [List.length_set, List.length_set])] at hcopy

/-- Repeated `+` on entry `n` of a row, where the cells are exact. -/
theorem row_incs {bound : Nat} (hc : cells.ExactTo bound) {n : Nat} (hn : n < l.length)
    (k : Nat) (hk : l.getD n 0 + k ≤ bound) :
    BigStep cells (List.replicate k .inc_val) ⟨base + n, row left base l, i, o⟩
      ⟨base + n, row left base (l.set n (l.getD n 0 + k)), i, o⟩ := by
  have hself : l.set n (l.getD n 0) = l := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some,
      List.set_getElem_self]
  induction k with
  | zero => rw [Nat.add_zero, hself]; exact .nil _
  | succ k ih =>
      rw [List.replicate_succ']
      refine bigStep_append (ih (by omega)) ?_
      have hget : (l.set n (l.getD n 0 + k)).getD n 0 = l.getD n 0 + k := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set, if_pos rfl, if_pos hn,
          Option.getD_some]
      have h := row_inc (cells := cells) (left := left) (base := base)
        (l := l.set n (l.getD n 0 + k)) (x := l.getD n 0 + (k + 1)) i o
        (by rwa [List.length_set]) (by rw [hget, hc.incr_eq _ (by omega), Nat.add_assoc])
      rwa [List.set_set] at h

/-- Repeated `-` on entry `n` of a row, where the cells are exact. -/
theorem row_decs {bound : Nat} (hc : cells.ExactTo bound) {n v : Nat} (hn : n < l.length) :
    ∀ k, l.getD n 0 = v + k → v + k ≤ bound →
      BigStep cells (List.replicate k .dec_val) ⟨base + n, row left base l, i, o⟩
        ⟨base + n, row left base (l.set n v), i, o⟩ := by
  intro k
  induction k generalizing l with
  | zero =>
      intro hv _
      have hself : l.set n v = l := by
        rw [← Nat.add_zero v, ← hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn,
          Option.getD_some, List.set_getElem_self]
      rw [hself]
      exact .nil _
  | succ k ih =>
      intro hv hk
      have hget : (l.set n (v + k)).getD n 0 = v + k := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set, if_pos rfl, if_pos hn,
          Option.getD_some]
      have hstep := row_dec (cells := cells) (left := left) (base := base) (x := v + k) i o hn
        (by rw [hv]; exact hc.decr_eq (v + k) (by omega))
      have hrest := ih (l := l.set n (v + k)) (by rwa [List.length_set]) hget (by omega)
      rw [List.set_set] at hrest
      exact bigStep_append (p := [.dec_val]) hstep hrest

/-- A loop on a zero entry of a row does nothing. -/
theorem row_loop_zero {body : Program} (n : Nat) (h : l.getD n 0 = 0) :
    BigStep cells [.loop body] ⟨base + n, row left base l, i, o⟩
      ⟨base + n, row left base l, i, o⟩ :=
  .skip ((row_apply left base l n).trans h) (.nil _)

/-- A loop whose body clears its entry of a row runs once. -/
theorem row_loop_once {body : Program} {l' : List Nat} {i' o' : List Nat} (n : Nat)
    (h : l.getD n 0 ≠ 0)
    (hbody : BigStep cells body ⟨base + n, row left base l, i, o⟩
      ⟨base + n, row left base l', i', o'⟩) (h' : l'.getD n 0 = 0) :
    BigStep cells [.loop body] ⟨base + n, row left base l, i, o⟩
      ⟨base + n, row left base l', i', o'⟩ :=
  .again (fun h0 => h ((row_apply left base l n).symm.trans h0)) hbody
    (row_loop_zero i' o' n h')

/-- A loop that counts down on a row. `L m` is the row with `m` rounds to
    go. -/
theorem row_countLoop {body : Program} (n : Nat) (L : Nat → List Nat)
    (h0 : (L 0).getD n 0 = 0) (r : Nat)
    (h : ∀ m < r, (L (m + 1)).getD n 0 ≠ 0 ∧
      BigStep cells body ⟨base + n, row left base (L (m + 1)), i, o⟩
        ⟨base + n, row left base (L m), i, o⟩) :
    BigStep cells [.loop body] ⟨base + n, row left base (L r), i, o⟩
      ⟨base + n, row left base (L 0), i, o⟩ :=
  bigStep_countLoop (fun m => ⟨base + n, row left base (L m), i, o⟩)
    ((row_apply left base _ n).trans h0) r fun m hm =>
      ⟨fun hz => (h m hm).1 ((row_apply left base _ n).symm.trans hz), (h m hm).2⟩

end Blocks

end LeanBF
