/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.DecimalCompiler
import LeanBF.Theory.Row
import LeanBF.Theory.Unary.Tape

/-!
# Constants and Countdowns

More blocks that start and end on cell `0`, for cells that hold more than a
bit: adding a constant to a cell, subtracting one, and a loop that counts down.

## Theorems

* `holdsBit_of_exactTo`: Exact cells hold a bit.
* `home_incs`: Adding a constant to a cell.
* `home_decs`: Subtracting a constant from a cell.
* `home_countLoop`: A loop that counts down.
-/

namespace LeanBF

/-- Cells exact beyond `1` can hold a bit. -/
theorem holdsBit_of_exactTo {cells : Cells} {bound : Nat} (hc : cells.ExactTo bound)
    (hb : 1 ≤ bound) : cells.HoldsBit :=
  ⟨hc.incr_eq 0 hb, hc.decr_eq 0 hb, hc.store_eq 0 (Nat.zero_le _), hc.store_eq 1 hb⟩

namespace Unary

open Function (update)

variable {cells : Cells} {bound : Nat}

/-- Adding a constant to a cell. -/
theorem home_incs (hc : cells.ExactTo bound) (z : Int) (T : Int → Nat) (i o : List Nat) (k : Nat)
    (h : T z + k ≤ bound) : Home cells (incsAt z k) (T, i, o) (update T z (T z + k), i, o) := by
  refine home_atCell (show BigStep cells _ ⟨z, T, i, o⟩ ⟨z, update T z (T z + k), i, o⟩ from ?_)
  induction k with
  | zero => rw [Nat.add_zero, Function.update_eq_self]; exact .nil _
  | succ k ih =>
      have hstep := bigStep_inc cells z (update T z (T z + k)) i o
      rw [Function.update_self, Function.update_idem, hc.incr_eq _ (by omega)] at hstep
      rw [List.replicate_succ']
      exact bigStep_append (ih (by omega)) hstep

/-- Subtracting a constant from a cell. -/
theorem home_decs (hc : cells.ExactTo bound) (z : Int) (T : Int → Nat) (i o : List Nat)
    (k v : Nat) (hv : T z = v + k) (h : v + k ≤ bound) :
    Home cells (decsAt z k) (T, i, o) (update T z v, i, o) := by
  refine home_atCell (show BigStep cells _ ⟨z, T, i, o⟩ ⟨z, update T z v, i, o⟩ from ?_)
  induction k generalizing T with
  | zero => rw [← Nat.add_zero v, ← hv, Function.update_eq_self]; exact .nil _
  | succ k ih =>
      have hstep := bigStep_dec cells z T i o
      rw [hv, ← Nat.add_assoc, hc.decr_eq (v + k) (by omega)] at hstep
      have hrest := ih (update T z (v + k)) (Function.update_self _ _ _) (by omega)
      rw [Function.update_idem] at hrest
      exact bigStep_append (p := [.dec_val]) hstep hrest

/-- A loop that counts down. `S m` is what there is with `m` rounds to go. -/
theorem home_countLoop {z : Int} {body : Program} (S : Nat → (Int → Nat) × List Nat × List Nat)
    (h0 : (S 0).1 z = 0) :
    ∀ n, (∀ m < n, (S (m + 1)).1 z ≠ 0 ∧ Home cells body (S (m + 1)) (S m)) →
      Home cells (whileCell z body) (S n) (S 0)
  | 0, _ => home_while_zero h0
  | n + 1, h => home_while_step (h n (Nat.lt_succ_self n)).1 (h n (Nat.lt_succ_self n)).2
      (home_countLoop S h0 n fun m hm => h m (Nat.lt_succ_of_lt hm))

end Unary

end LeanBF
