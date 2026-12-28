/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.UnaryCompiler
import LeanBF.Theory.BigStep
import Mathlib.Logic.Function.Basic

/-!
# The Unary Tape

What the building blocks of `Core.UnaryCompiler` do. Every block starts and
ends on cell `0`, so each is described by `Home`: which tape, input and output
it turns into which.

`tapeOf` is the tape with a row of `1`s on each side of the control cells. The
blocks that touch a counter take one `tapeOf` to another, so nothing after
this module needs to look at the rows themselves.

## Main definitions

* `Home`: A program runs from cell `0` back to cell `0`.
* `tapeOf`: Control cells `0` to `b`, with a counter on each side.

## Theorems

* `bigStep_movePtr`: Moving the pointer.
* `bigStep_scanRight`: Moving right to the nearest `0`.
* `bigStep_scanLeft`: Moving left to the nearest `0`.
* `home_append`: Blocks compose.
* `home_atCell`: A block that works at one cell.
* `home_set`: Turning a `0` into a `1`.
* `home_clear`: Turning a `1` into a `0`.
* `home_while_zero`: A loop on a zero cell does nothing.
* `home_while_step`: A loop on a nonzero cell runs its body and repeats.
* `home_while_once`: A loop whose body clears its cell runs once.
* `tapeOf_control`: Reading a control cell.
* `update_tapeOf`: Writing a control cell.
* `tapeOf_right`: Reading the right-hand counter.
* `tapeOf_left`: Reading the left-hand counter.
* `home_incRight`: Adding one on the right.
* `home_decRight`: Subtracting one on the right.
* `home_incLeft`: Adding one on the left.
* `home_decLeft`: Subtracting one on the left.
-/

namespace LeanBF

namespace Unary

open Compiler (movePtr)
open Function (update)

/-- The program runs with the pointer starting and ending on cell `0`, turning
    one tape, input and output into another. -/
def Home (cells : Cells) (p : Program) (a b : (Int → Nat) × List Nat × List Nat) : Prop :=
  BigStep cells p ⟨0, a.1, a.2.1, a.2.2⟩ ⟨0, b.1, b.2.1, b.2.2⟩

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

variable {cells : Cells} {p q : Program} {a b c : (Int → Nat) × List Nat × List Nat}

/-- Blocks compose. -/
theorem home_append (h : Home cells p a b) (h' : Home cells q b c) : Home cells (p ++ q) a c :=
  bigStep_append h h'

/-- A block that goes to cell `z`, works there, and returns. -/
theorem home_atCell {z : Int}
    (h : BigStep cells p ⟨z, a.1, a.2.1, a.2.2⟩ ⟨z, b.1, b.2.1, b.2.2⟩) :
    Home cells (atCell z p) a b :=
  bigStep_append (bigStep_append (bigStep_movePtr cells 0 z _ _ _) h)
    (bigStep_movePtr cells z 0 _ _ _)

/-- `+` turns a `0` into a `1`. -/
theorem home_set (hb : cells.HoldsBit) {z : Int} {T : Int → Nat} (h : T z = 0)
    (i o : List Nat) :
    Home cells (atCell z [.inc_val]) (T, i, o) (update T z 1, i, o) := by
  refine home_atCell (.cmd (congrArg some ?_) (.nil _))
  refine State.ext rfl (funext fun j => ?_) rfl rfl
  change (if j = z then cells.incr (T j) else T j) = update T z 1 j
  rw [Function.update_apply]
  by_cases hj : j = z
  · rw [if_pos hj, if_pos hj, hj, h, hb.incr_zero]
  · rw [if_neg hj, if_neg hj]

/-- `-` turns a `1` into a `0`. -/
theorem home_clear (hb : cells.HoldsBit) {z : Int} {T : Int → Nat} (h : T z = 1)
    (i o : List Nat) :
    Home cells (atCell z [.dec_val]) (T, i, o) (update T z 0, i, o) := by
  refine home_atCell (.cmd (congrArg some ?_) (.nil _))
  refine State.ext rfl (funext fun j => ?_) rfl rfl
  change (if j = z then cells.decr (T j) else T j) = update T z 0 j
  rw [Function.update_apply]
  by_cases hj : j = z
  · rw [if_pos hj, if_pos hj, hj, h, hb.decr_one]
  · rw [if_neg hj, if_neg hj]

/-- A loop on a zero cell does nothing. -/
theorem home_while_zero {z : Int} (h : a.1 z = 0) : Home cells (whileCell z p) a a :=
  home_atCell (.skip h (.nil _))

/-- A loop on a nonzero cell runs its body and repeats. -/
theorem home_while_step {z : Int} (h : a.1 z ≠ 0) (hbody : Home cells p a b)
    (hrest : Home cells (whileCell z p) b c) : Home cells (whileCell z p) a c := by
  -- The rest of the loop, seen from cell `z` instead of from cell `0`.
  rcases bigStep_append_inv hrest _ _ rfl with ⟨v, hv, hback⟩
  rcases bigStep_append_inv hv _ _ rfl with ⟨u, hu, hloop⟩
  cases bigStep_deterministic hu (bigStep_movePtr cells 0 z _ _ _)
  refine bigStep_append (bigStep_append (bigStep_movePtr cells 0 z _ _ _) ?_) hback
  exact .again h (bigStep_append (bigStep_append (bigStep_movePtr cells z 0 _ _ _) hbody)
    (bigStep_movePtr cells 0 z _ _ _)) hloop

/-- A loop whose body leaves its cell at zero runs once. -/
theorem home_while_once {z : Int} (h : a.1 z ≠ 0) (hbody : Home cells p a b)
    (h0 : b.1 z = 0) : Home cells (whileCell z p) a b :=
  home_while_step h hbody (home_while_zero h0)

/-- The tape with control cells `0` to `b` and a counter in unary on each
    side: `x` to the right of cell `b` and `y` to the left of cell `0`. -/
def tapeOf (b : Int) (ctl : Int → Nat) (x y : Nat) : Int → Nat := fun j =>
  if b < j then (if j ≤ b + x then 1 else 0)
  else if j < 0 then (if -(y : Int) ≤ j then 1 else 0)
  else ctl j

section Tape

variable {b : Int} {ctl : Int → Nat} {x y : Nat}

/-- Reading a control cell. -/
theorem tapeOf_control {j : Int} (h0 : 0 ≤ j) (hb : j ≤ b) : tapeOf b ctl x y j = ctl j := by
  unfold tapeOf
  rw [if_neg (by omega), if_neg (by omega)]

/-- Writing a control cell. -/
theorem update_tapeOf {j : Int} (h0 : 0 ≤ j) (hb : j ≤ b) (v : Nat) :
    update (tapeOf b ctl x y) j v = tapeOf b (update ctl j v) x y := by
  funext i
  unfold tapeOf
  rw [Function.update_apply, Function.update_apply]
  by_cases hi : i = j
  · rw [if_pos hi, if_neg (by omega), if_neg (by omega), if_pos hi]
  · rw [if_neg hi, if_neg hi]

/-- Reading the right-hand counter. -/
theorem tapeOf_right {j : Int} (h : b < j) :
    tapeOf b ctl x y j = if j ≤ b + x then 1 else 0 := by
  unfold tapeOf
  rw [if_pos h]

/-- Reading the left-hand counter. -/
theorem tapeOf_left {j : Int} (hb : 0 ≤ b) (h : j < 0) :
    tapeOf b ctl x y j = if -(y : Int) ≤ j then 1 else 0 := by
  unfold tapeOf
  rw [if_neg (by omega), if_pos h]

variable {cells : Cells}

/-- Adding one to the right-hand counter. -/
theorem home_incRight (hc : cells.HoldsBit) (hb : 0 ≤ b) (h0 : ctl b = 0) (i o : List Nat) :
    Home cells (incRight b) (tapeOf b ctl x y, i, o) (tapeOf b ctl (x + 1) y, i, o) := by
  apply home_atCell
  refine .cmd rfl (bigStep_append (p := [_])
    (bigStep_scanRight cells (tapeOf b ctl x y) i o x (b + 1) ?_ ?_) ?_)
  · intro j hj hj'
    rw [tapeOf_right (by omega), if_pos (by omega)]
    exact Nat.one_ne_zero
  · rw [tapeOf_right (by omega), if_neg (by omega)]
  · have hset : (⟨b + 1 + x, tapeOf b ctl x y, i, o⟩ : State).modifyCell cells.incr =
        ⟨b + 1 + x, tapeOf b ctl (x + 1) y, i, o⟩ := by
      refine State.ext rfl (funext fun j => ?_) rfl rfl
      change (if j = b + 1 + x then cells.incr (tapeOf b ctl x y j) else tapeOf b ctl x y j) =
        tapeOf b ctl (x + 1) y j
      by_cases hj : j = b + 1 + x
      · rw [if_pos hj, tapeOf_right (by omega), if_neg (by omega), tapeOf_right (by omega),
          if_pos (by omega), hc.incr_zero]
      · rw [if_neg hj]
        unfold tapeOf
        by_cases h1 : b < j
        · rw [if_pos h1, if_pos h1]
          exact if_congr (by omega) rfl rfl
        · rw [if_neg h1, if_neg h1]
    refine .cmd (congrArg some hset) ?_
    have hscan := bigStep_scanLeft cells (tapeOf b ctl (x + 1) y) i o (x + 1) (b + 1 + x) ?_ ?_
    · rwa [show b + 1 + (x : Int) - ((x + 1 : Nat) : Int) = b by omega] at hscan
    · intro j hj hj'
      rw [tapeOf_right (by omega), if_pos (by omega)]
      exact Nat.one_ne_zero
    · rw [show b + 1 + (x : Int) - ((x + 1 : Nat) : Int) = b by omega,
        tapeOf_control hb (Int.le_refl b), h0]

/-- Subtracting one from the right-hand counter. -/
theorem home_decRight (hc : cells.HoldsBit) (hb : 0 ≤ b) (h0 : ctl b = 0) (i o : List Nat) :
    Home cells (decRight b) (tapeOf b ctl (x + 1) y, i, o) (tapeOf b ctl x y, i, o) := by
  apply home_atCell
  refine .cmd rfl (bigStep_append (p := [_])
    (bigStep_scanRight cells (tapeOf b ctl (x + 1) y) i o (x + 1) (b + 1) ?_ ?_) (.cmd rfl ?_))
  · intro j hj hj'
    rw [tapeOf_right (by omega), if_pos (by omega)]
    exact Nat.one_ne_zero
  · rw [tapeOf_right (by omega), if_neg (by omega)]
  · have hset : (⟨b + 1 + ((x + 1 : Nat) : Int) - 1, tapeOf b ctl (x + 1) y, i, o⟩ :
        State).modifyCell cells.decr = ⟨b + 1 + x, tapeOf b ctl x y, i, o⟩ := by
      refine State.ext (show b + 1 + ((x + 1 : Nat) : Int) - 1 = b + 1 + x by omega)
        (funext fun j => ?_) rfl rfl
      change (if j = b + 1 + ((x + 1 : Nat) : Int) - 1 then cells.decr (tapeOf b ctl (x + 1) y j)
        else tapeOf b ctl (x + 1) y j) = tapeOf b ctl x y j
      by_cases hj : j = b + 1 + x
      · rw [if_pos (by omega), tapeOf_right (by omega), if_pos (by omega),
          tapeOf_right (by omega), if_neg (by omega), hc.decr_one]
      · rw [if_neg (by omega)]
        unfold tapeOf
        by_cases h1 : b < j
        · rw [if_pos h1, if_pos h1]
          exact if_congr (by omega) rfl rfl
        · rw [if_neg h1, if_neg h1]
    refine .cmd (congrArg some hset) (.cmd rfl ?_)
    change BigStep cells _ ⟨b + 1 + x - 1, _, i, o⟩ _
    have hscan := bigStep_scanLeft cells (tapeOf b ctl x y) i o x (b + 1 + x - 1) ?_ ?_
    · rwa [show b + 1 + (x : Int) - 1 - x = b by omega] at hscan
    · intro j hj hj'
      rw [tapeOf_right (by omega), if_pos (by omega)]
      exact Nat.one_ne_zero
    · rw [show b + 1 + (x : Int) - 1 - x = b by omega, tapeOf_control hb (Int.le_refl b), h0]

/-- Adding one to the left-hand counter. -/
theorem home_incLeft (hc : cells.HoldsBit) (hb : 0 ≤ b) (h0 : ctl 0 = 0) (i o : List Nat) :
    Home cells incLeft (tapeOf b ctl x y, i, o) (tapeOf b ctl x (y + 1), i, o) := by
  refine .cmd rfl (bigStep_append (p := [_])
    (bigStep_scanLeft cells (tapeOf b ctl x y) i o y (0 - 1) ?_ ?_) ?_)
  · intro j hj hj'
    rw [tapeOf_left hb (by omega), if_pos (by omega)]
    exact Nat.one_ne_zero
  · rw [tapeOf_left hb (by omega), if_neg (by omega)]
  · have hset : (⟨0 - 1 - y, tapeOf b ctl x y, i, o⟩ : State).modifyCell cells.incr =
        ⟨0 - 1 - y, tapeOf b ctl x (y + 1), i, o⟩ := by
      refine State.ext rfl (funext fun j => ?_) rfl rfl
      change (if j = 0 - 1 - (y : Int) then cells.incr (tapeOf b ctl x y j)
        else tapeOf b ctl x y j) = tapeOf b ctl x (y + 1) j
      by_cases hj : j = 0 - 1 - (y : Int)
      · rw [if_pos hj, tapeOf_left hb (by omega), if_neg (by omega), tapeOf_left hb (by omega),
          if_pos (by omega), hc.incr_zero]
      · rw [if_neg hj]
        unfold tapeOf
        by_cases h1 : j < 0
        · rw [if_neg (show ¬b < j by omega), if_neg (show ¬b < j by omega), if_pos h1, if_pos h1]
          exact if_congr (by omega) rfl rfl
        · rw [if_neg h1, if_neg h1]
    refine .cmd (congrArg some hset) ?_
    have hscan := bigStep_scanRight cells (tapeOf b ctl x (y + 1)) i o (y + 1) (0 - 1 - y) ?_ ?_
    · rwa [show 0 - 1 - (y : Int) + ((y + 1 : Nat) : Int) = 0 by omega] at hscan
    · intro j hj hj'
      rw [tapeOf_left hb (by omega), if_pos (by omega)]
      exact Nat.one_ne_zero
    · rw [show 0 - 1 - (y : Int) + ((y + 1 : Nat) : Int) = 0 by omega,
        tapeOf_control (Int.le_refl 0) hb, h0]

/-- Subtracting one from the left-hand counter. -/
theorem home_decLeft (hc : cells.HoldsBit) (hb : 0 ≤ b) (h0 : ctl 0 = 0) (i o : List Nat) :
    Home cells decLeft (tapeOf b ctl x (y + 1), i, o) (tapeOf b ctl x y, i, o) := by
  refine .cmd rfl (bigStep_append (p := [_])
    (bigStep_scanLeft cells (tapeOf b ctl x (y + 1)) i o (y + 1) (0 - 1) ?_ ?_) (.cmd rfl ?_))
  · intro j hj hj'
    rw [tapeOf_left hb (by omega), if_pos (by omega)]
    exact Nat.one_ne_zero
  · rw [tapeOf_left hb (by omega), if_neg (by omega)]
  · have hset : (⟨0 - 1 - ((y + 1 : Nat) : Int) + 1, tapeOf b ctl x (y + 1), i, o⟩ :
        State).modifyCell cells.decr = ⟨0 - 1 - y, tapeOf b ctl x y, i, o⟩ := by
      refine State.ext (show 0 - 1 - ((y + 1 : Nat) : Int) + 1 = 0 - 1 - y by omega)
        (funext fun j => ?_) rfl rfl
      change (if j = 0 - 1 - ((y + 1 : Nat) : Int) + 1 then
        cells.decr (tapeOf b ctl x (y + 1) j) else tapeOf b ctl x (y + 1) j) =
          tapeOf b ctl x y j
      by_cases hj : j = 0 - 1 - (y : Int)
      · rw [if_pos (by omega), tapeOf_left hb (by omega), if_pos (by omega),
          tapeOf_left hb (by omega), if_neg (by omega), hc.decr_one]
      · rw [if_neg (by omega)]
        unfold tapeOf
        by_cases h1 : j < 0
        · rw [if_neg (show ¬b < j by omega), if_neg (show ¬b < j by omega), if_pos h1, if_pos h1]
          exact if_congr (by omega) rfl rfl
        · rw [if_neg h1, if_neg h1]
    refine .cmd (congrArg some hset) (.cmd rfl ?_)
    change BigStep cells _ ⟨0 - 1 - y + 1, _, i, o⟩ _
    have hscan := bigStep_scanRight cells (tapeOf b ctl x y) i o y (0 - 1 - y + 1) ?_ ?_
    · rwa [show 0 - 1 - (y : Int) + 1 + y = 0 by omega] at hscan
    · intro j hj hj'
      rw [tapeOf_left hb (by omega), if_pos (by omega)]
      exact Nat.one_ne_zero
    · rw [show 0 - 1 - (y : Int) + 1 + y = 0 by omega, tapeOf_control (Int.le_refl 0) hb, h0]

end Tape

end Unary

end LeanBF
