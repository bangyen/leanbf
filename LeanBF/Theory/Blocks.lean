/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Compiler
import LeanBF.Theory.BigStep
import Mathlib.Logic.Function.Iterate

/-!
# Building Blocks for Verified Programs

What the common Brainfuck idioms do, stated so that they can be used inside a
larger program. Each is a `BigStep`, from any tape, at any position, with any
input and output, so `bigStep_append` joins them in the order the program runs
them. `Theory.Idioms` proves the same idioms as whole programs of their own.

They hold for any cells. All that is asked is that `-` counts down to zero
from the value in question, which is `Cells.CountsDown`: true of any number
for unbounded cells, and of `0` to `255` for bytes. What `+` does on the way
is left as it is, so moving `n` into a cell applies `+` to it `n` times,
wrapping round or not as the cells do.

A loop that counts down is proved with `bigStep_countLoop`, which asks for the
state after each round and a proof that the body goes from one to the next.

## Main definitions

* `Cells.CountsDown`: `-` counts down to zero from a number.
* `moveTo`: Move the current cell to one a given distance away.
* `copyTo`: Move the current cell to two others.

## Theorems

* `countsDown_unbounded`: Unbounded cells count down from any number.
* `countsDown_byte`: Bytes count down from any byte.
* `iterate_incr_unbounded`: Repeated `+` adds.
* `iterate_incr_byte`: Repeated `+` on a byte adds, modulo `256`.
* `modifyCell_eq`: Changing the current cell, as an update of the tape.
* `bigStep_inc`: What `+` does.
* `bigStep_dec`: What `-` does.
* `bigStep_read`: What `,` does.
* `bigStep_write`: What `.` does.
* `bigStep_movePtr`: Moving the pointer.
* `movePtr_shift`: Moving the pointer depends only on the distance.
* `bigStep_scanRight`: `[>]` moves right to the nearest `0`.
* `bigStep_scanLeft`: `[<]` moves left to the nearest `0`.
* `bigStep_countLoop`: A loop that counts down.
* `bigStep_clear`: `[-]` clears the current cell.
* `bigStep_moveTo`: What `moveTo` does.
* `bigStep_copyTo`: What `copyTo` does.
-/

namespace LeanBF

open Compiler (movePtr)
open Function (update)

/-- `-` counts down to zero from `n`, one at a time. -/
def Cells.CountsDown (cells : Cells) (n : Nat) : Prop := ∀ m < n, cells.decr (m + 1) = m

/-- Unbounded cells count down from any number. -/
theorem countsDown_unbounded (n : Nat) : Cells.unbounded.CountsDown n := fun _ _ => rfl

/-- Bytes count down from any byte. -/
theorem countsDown_byte {n : Nat} (h : n < 256) : Cells.byte.CountsDown n := fun m hm => by
  change (m + 1 + 255) % 256 = m
  omega

/-- Repeated `+` on an unbounded cell adds. -/
theorem iterate_incr_unbounded (m : Nat) : ∀ n, Cells.unbounded.incr^[n] m = m + n
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', iterate_incr_unbounded m n]
      rfl

/-- Repeated `+` on a byte adds, modulo `256`. -/
theorem iterate_incr_byte {m : Nat} (h : m < 256) :
    ∀ n, Cells.byte.incr^[n] m = (m + n) % 256
  | 0 => (Nat.mod_eq_of_lt h).symm
  | n + 1 => by
      rw [Function.iterate_succ_apply', iterate_incr_byte h n]
      change ((m + n) % 256 + 1) % 256 = (m + (n + 1)) % 256
      omega

section Commands

variable (cells : Cells) (p : Int) (T : Int → Nat) (i o : List Nat)

/-- Changing the current cell, written as an update of the tape. -/
theorem modifyCell_eq (f : Nat → Nat) :
    (⟨p, T, i, o⟩ : State).modifyCell f = ⟨p, update T p (f (T p)), i, o⟩ := by
  refine State.ext rfl (funext fun j => ?_) rfl rfl
  change (if j = p then f (T j) else T j) = update T p (f (T p)) j
  rw [Function.update_apply]
  by_cases h : j = p
  · rw [if_pos h, if_pos h, h]
  · rw [if_neg h, if_neg h]

/-- `+` changes the current cell. -/
theorem bigStep_inc :
    BigStep cells [.inc_val] ⟨p, T, i, o⟩ ⟨p, update T p (cells.incr (T p)), i, o⟩ :=
  .cmd (congrArg some (modifyCell_eq p T i o _)) (.nil _)

/-- `-` changes the current cell. -/
theorem bigStep_dec :
    BigStep cells [.dec_val] ⟨p, T, i, o⟩ ⟨p, update T p (cells.decr (T p)), i, o⟩ :=
  .cmd (congrArg some (modifyCell_eq p T i o _)) (.nil _)

/-- `,` stores the next input value, or `0` at the end of the input. -/
theorem bigStep_read :
    BigStep cells [.read] ⟨p, T, i, o⟩
      ⟨p, update T p (cells.store (i.headD 0)), i.tail, o⟩ := by
  have htape : (fun j => if j = p then cells.store (i.headD 0) else T j) =
      update T p (cells.store (i.headD 0)) :=
    funext fun j => (Function.update_apply T p _ j).symm
  rw [← htape]
  exact .cmd rfl (.nil _)

/-- `.` writes the current cell. -/
theorem bigStep_write : BigStep cells [.write] ⟨p, T, i, o⟩ ⟨p, T, i, T p :: o⟩ :=
  .cmd rfl (.nil _)

end Commands

/-- Moving the pointer changes nothing else. -/
theorem bigStep_movePtr (cells : Cells) (p q : Int) (T : Int → Nat) (i o : List Nat) :
    BigStep cells (movePtr p q) ⟨p, T, i, o⟩ ⟨q, T, i, o⟩ := by
  have hr : ∀ (n : Nat) (p : Int),
      BigStep cells (List.replicate n .inc_ptr) ⟨p, T, i, o⟩ ⟨p + n, T, i, o⟩ := by
    intro n
    induction n with
    | zero => intro p; rw [show p + (0 : Nat) = p by omega]; exact .nil _
    | succ n ih =>
        intro p
        rw [show p + ((n + 1 : Nat) : Int) = p + 1 + n by omega]
        exact .cmd rfl (ih (p + 1))
  have hl : ∀ (n : Nat) (p : Int),
      BigStep cells (List.replicate n .dec_ptr) ⟨p, T, i, o⟩ ⟨p - n, T, i, o⟩ := by
    intro n
    induction n with
    | zero => intro p; rw [show p - (0 : Nat) = p by omega]; exact .nil _
    | succ n ih =>
        intro p
        rw [show p - ((n + 1 : Nat) : Int) = p - 1 - n by omega]
        exact .cmd rfl (ih (p - 1))
  unfold movePtr
  by_cases h : p < q
  · rw [if_pos h]
    have := hr (q - p).toNat p
    rwa [show p + ((q - p).toNat : Int) = q by omega] at this
  · rw [if_neg h]
    have := hl (p - q).toNat p
    rwa [show p - ((p - q).toNat : Int) = q by omega] at this

/-- `[>]` moves right over `n` nonzero cells to a zero. -/
theorem bigStep_scanRight (cells : Cells) (T : Int → Nat) (i o : List Nat) :
    ∀ (n : Nat) (p : Int), (∀ j : Int, p ≤ j → j < p + n → T j ≠ 0) → T (p + n) = 0 →
      BigStep cells [.loop [.inc_ptr]] ⟨p, T, i, o⟩ ⟨p + n, T, i, o⟩
  | 0, p, _, h0 => by
      rw [show p + ((0 : Nat) : Int) = p by omega] at h0 ⊢
      exact .skip h0 (.nil _)
  | n + 1, p, h, h0 => by
      rw [show p + ((n + 1 : Nat) : Int) = p + 1 + n by omega] at h h0 ⊢
      exact .again (h p (by omega) (by omega)) (.cmd rfl (.nil _))
        (bigStep_scanRight cells T i o n (p + 1) (fun j hj => h j (by omega)) h0)

/-- `[<]` moves left over `n` nonzero cells to a zero. -/
theorem bigStep_scanLeft (cells : Cells) (T : Int → Nat) (i o : List Nat) :
    ∀ (n : Nat) (p : Int), (∀ j : Int, p - n < j → j ≤ p → T j ≠ 0) → T (p - n) = 0 →
      BigStep cells [.loop [.dec_ptr]] ⟨p, T, i, o⟩ ⟨p - n, T, i, o⟩
  | 0, p, _, h0 => by
      rw [show p - ((0 : Nat) : Int) = p by omega] at h0 ⊢
      exact .skip h0 (.nil _)
  | n + 1, p, h, h0 => by
      rw [show p - ((n + 1 : Nat) : Int) = p - 1 - n by omega] at h h0 ⊢
      exact .again (h p (by omega) (by omega)) (.cmd rfl (.nil _))
        (bigStep_scanLeft cells T i o n (p - 1) (fun j hj hj' => h j hj (by omega)) h0)

/-- Moving the pointer depends only on the distance. -/
theorem movePtr_shift (p a b : Int) : movePtr (p + a) (p + b) = movePtr a b := by
  unfold movePtr
  rw [show p + b - (p + a) = b - a by omega, show p + a - (p + b) = a - b by omega]
  exact if_congr (by omega) rfl rfl

/-- A loop that counts down. `S n` is the state with `n` rounds to go: the
    current cell is zero exactly at `S 0`, and the body goes from each state
    to the one before. -/
theorem bigStep_countLoop {cells : Cells} {body : Program} (S : Nat → State)
    (h0 : (S 0).currentVal = 0) :
    ∀ n, (∀ m < n, (S (m + 1)).currentVal ≠ 0 ∧ BigStep cells body (S (m + 1)) (S m)) →
      BigStep cells [.loop body] (S n) (S 0)
  | 0, _ => .skip h0 (.nil _)
  | n + 1, h => .again (h n (Nat.lt_succ_self n)).1 (h n (Nat.lt_succ_self n)).2
      (bigStep_countLoop S h0 n fun m hm => h m (Nat.lt_succ_of_lt hm))

/-- `[-]` clears the current cell and changes nothing else. -/
theorem bigStep_clear {cells : Cells} {p : Int} {T : Int → Nat} (h : cells.CountsDown (T p))
    (i o : List Nat) :
    BigStep cells Compiler.clearHere ⟨p, T, i, o⟩ ⟨p, update T p 0, i, o⟩ := by
  have hloop := bigStep_countLoop (cells := cells) (body := [.dec_val])
    (fun n => ⟨p, update T p n, i, o⟩) (Function.update_self p 0 T) (T p) fun m hm => ?_
  · change BigStep cells _ ⟨p, update T p (T p), i, o⟩ _ at hloop
    rwa [Function.update_eq_self] at hloop
  · refine ⟨?_, ?_⟩
    · change update T p (m + 1) p ≠ 0
      rw [Function.update_self]
      exact Nat.succ_ne_zero m
    · have hdec := bigStep_dec cells p (update T p (m + 1)) i o
      rwa [Function.update_self, h m hm, Function.update_idem] at hdec

/-- Move the current cell to the one at distance `d`, by counting it down.
    `[->+<]` is `moveTo 1` and `[-<+>]` is `moveTo (-1)`. -/
def moveTo (d : Int) : Program :=
  [.loop ([.dec_val] ++ (movePtr 0 d ++ ([.inc_val] ++ movePtr d 0)))]

/-- Move the current cell to both of the ones at distances `d` and `e`.
    `[->+>+<<]` is `copyTo 1 2`. -/
def copyTo (d e : Int) : Program :=
  [.loop ([.dec_val] ++ (movePtr 0 d ++ ([.inc_val] ++ (movePtr d e ++ ([.inc_val] ++
    movePtr e 0)))))]

/-- `moveTo d` applies `+` to the target as many times as the current cell
    counts, and leaves the current cell at zero. -/
theorem bigStep_moveTo {cells : Cells} {p d : Int} {T : Int → Nat} (hd : d ≠ 0)
    (h : cells.CountsDown (T p)) (i o : List Nat) :
    BigStep cells (moveTo d) ⟨p, T, i, o⟩
      ⟨p, update (update T p 0) (p + d) (cells.incr^[T p] (T (p + d))), i, o⟩ := by
  -- With `n` rounds to go, `T p - n` have been moved.
  let S : Nat → Int → Nat := fun n =>
    update (update T p n) (p + d) (cells.incr^[T p - n] (T (p + d)))
  have hSp : ∀ n, S n p = n := fun n => by
    change update (update T p n) (p + d) _ p = n
    rw [Function.update_of_ne (by omega), Function.update_self]
  have hSd : ∀ n, S n (p + d) = cells.incr^[T p - n] (T (p + d)) :=
    fun n => Function.update_self _ _ _
  have hloop := bigStep_countLoop (cells := cells)
    (body := [.dec_val] ++ (movePtr 0 d ++ ([.inc_val] ++ movePtr d 0)))
    (fun n => ⟨p, S n, i, o⟩) (hSp 0) (T p) fun m hm => ?_
  · have hstart : S (T p) = T := by
      change update (update T p (T p)) (p + d) (cells.incr^[T p - T p] (T (p + d))) = T
      rw [Function.update_eq_self, Nat.sub_self]
      exact Function.update_eq_self _ _
    change BigStep cells _ ⟨p, S (T p), i, o⟩ _ at hloop
    rwa [hstart] at hloop
  · refine ⟨?_, ?_⟩
    · change S (m + 1) p ≠ 0
      rw [hSp]
      exact Nat.succ_ne_zero m
    · have hgo := bigStep_movePtr cells (p + 0) (p + d) (update (S (m + 1)) p m) i o
      have hback := bigStep_movePtr cells (p + d) (p + 0) (S m) i o
      rw [movePtr_shift, Int.add_zero] at hgo hback
      have hdec := bigStep_dec cells p (S (m + 1)) i o
      rw [hSp, h m hm] at hdec
      have hinc := bigStep_inc cells (p + d) (update (S (m + 1)) p m) i o
      have hnext : update (update (S (m + 1)) p m) (p + d)
          (cells.incr (update (S (m + 1)) p m (p + d))) = S m := by
        have hval : cells.incr (update (S (m + 1)) p m (p + d)) =
            cells.incr^[T p - m] (T (p + d)) := by
          rw [Function.update_of_ne (by omega), hSd, ← Function.iterate_succ_apply' cells.incr]
          exact congrArg (fun n => cells.incr^[n] _) (by omega)
        rw [hval]
        funext j
        change update (update (update (update T p (m + 1)) (p + d) _) p m) (p + d) _ j =
          update (update T p m) (p + d) _ j
        rw [Function.update_apply, Function.update_apply _ (p + d)]
        by_cases hj : j = p + d
        · rw [if_pos hj, if_pos hj]
        · rw [if_neg hj, if_neg hj, Function.update_apply, Function.update_apply T]
          by_cases hjp : j = p
          · rw [if_pos hjp, if_pos hjp]
          · rw [if_neg hjp, if_neg hjp, Function.update_of_ne hj, Function.update_of_ne hjp]
      rw [hnext] at hinc
      exact bigStep_append hdec (bigStep_append hgo (bigStep_append hinc hback))

/-- `copyTo d e` applies `+` to both targets as many times as the current cell
    counts, and leaves the current cell at zero. -/
theorem bigStep_copyTo {cells : Cells} {p d e : Int} {T : Int → Nat} (hd : d ≠ 0) (he : e ≠ 0)
    (hde : d ≠ e) (h : cells.CountsDown (T p)) (i o : List Nat) :
    BigStep cells (copyTo d e) ⟨p, T, i, o⟩
      ⟨p, update (update (update T p 0) (p + d) (cells.incr^[T p] (T (p + d))))
        (p + e) (cells.incr^[T p] (T (p + e))), i, o⟩ := by
  let S : Nat → Int → Nat := fun n =>
    update (update (update T p n) (p + d) (cells.incr^[T p - n] (T (p + d))))
      (p + e) (cells.incr^[T p - n] (T (p + e)))
  have hSp : ∀ n, S n p = n := fun n => by
    change update (update (update T p n) (p + d) _) (p + e) _ p = n
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self]
  have hSd : ∀ n, S n (p + d) = cells.incr^[T p - n] (T (p + d)) := fun n =>
    (Function.update_of_ne (by omega) _ _).trans (Function.update_self _ _ _)
  have hSe : ∀ n, S n (p + e) = cells.incr^[T p - n] (T (p + e)) :=
    fun n => Function.update_self _ _ _
  have hloop := bigStep_countLoop (cells := cells)
    (body := [.dec_val] ++ (movePtr 0 d ++ ([.inc_val] ++ (movePtr d e ++ ([.inc_val] ++
      movePtr e 0)))))
    (fun n => ⟨p, S n, i, o⟩) (hSp 0) (T p) fun m hm => ?_
  · have hstart : S (T p) = T := by
      change update (update (update T p (T p)) (p + d) (cells.incr^[T p - T p] (T (p + d))))
        (p + e) (cells.incr^[T p - T p] (T (p + e))) = T
      rw [Function.update_eq_self, Nat.sub_self]
      change update (update T (p + d) (T (p + d))) (p + e) (T (p + e)) = T
      rw [Function.update_eq_self, Function.update_eq_self]
    change BigStep cells _ ⟨p, S (T p), i, o⟩ _ at hloop
    rwa [hstart] at hloop
  · refine ⟨?_, ?_⟩
    · change S (m + 1) p ≠ 0
      rw [hSp]
      exact Nat.succ_ne_zero m
    · let T₁ := update (S (m + 1)) p m
      let T₂ := update T₁ (p + d) (cells.incr (T₁ (p + d)))
      have h₁ := bigStep_movePtr cells (p + 0) (p + d) T₁ i o
      have h₂ := bigStep_movePtr cells (p + d) (p + e) T₂ i o
      have h₃ := bigStep_movePtr cells (p + e) (p + 0) (S m) i o
      rw [movePtr_shift, Int.add_zero] at h₁ h₃
      rw [movePtr_shift] at h₂
      have hdec := bigStep_dec cells p (S (m + 1)) i o
      rw [hSp, h m hm] at hdec
      have hinc := bigStep_inc cells (p + e) T₂ i o
      have hcount : ∀ x, cells.incr (cells.incr^[T p - (m + 1)] x) = cells.incr^[T p - m] x := by
        intro x
        rw [← Function.iterate_succ_apply' cells.incr]
        exact congrArg (fun n => cells.incr^[n] x) (by omega)
      have hnext : update T₂ (p + e) (cells.incr (T₂ (p + e))) = S m := by
        have hTd : T₁ (p + d) = cells.incr^[T p - (m + 1)] (T (p + d)) :=
          (Function.update_of_ne (by omega) _ _).trans (hSd (m + 1))
        have hTe : T₂ (p + e) = cells.incr^[T p - (m + 1)] (T (p + e)) :=
          (Function.update_of_ne (by omega) _ _).trans
            ((Function.update_of_ne (by omega) _ _).trans (hSe (m + 1)))
        rw [hTe, hcount]
        change update (update T₁ (p + d) (cells.incr (T₁ (p + d)))) (p + e) _ = S m
        rw [hTd, hcount]
        funext j
        change update (update (update (update (update (update T p (m + 1)) (p + d) _)
          (p + e) _) p m) (p + d) _) (p + e) _ j =
          update (update (update T p m) (p + d) _) (p + e) _ j
        by_cases hje : j = p + e
        · rw [hje, Function.update_self, Function.update_self]
        rw [Function.update_of_ne hje, Function.update_of_ne hje]
        by_cases hjd : j = p + d
        · rw [hjd, Function.update_self, Function.update_self]
        rw [Function.update_of_ne hjd, Function.update_of_ne hjd]
        by_cases hjp : j = p
        · rw [hjp, Function.update_self, Function.update_self]
        rw [Function.update_of_ne hjp, Function.update_of_ne hje, Function.update_of_ne hjd,
          Function.update_of_ne hjp, Function.update_of_ne hjp]
      rw [hnext] at hinc
      exact bigStep_append hdec (bigStep_append h₁ (bigStep_append (bigStep_inc cells _ T₁ i o)
        (bigStep_append h₂ (bigStep_append hinc h₃))))

end LeanBF
