/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Unary.Tape

/-!
# Unary Input and Output

The two ends of a program from `Core.UnaryCompiler`. `Unary.load` turns an
input of `n` `1`s into `2 ^ n`, by doubling once for each `1` it reads.
`Unary.print` undoes that: it halves `2 ^ x` down to `1` and writes a `1` each
time.

## Theorems

* `home_read`: Reading into a control cell.
* `home_moveBack`: Adding the left-hand counter to the right-hand one.
* `home_double`: Moving the right-hand counter left, doubled.
* `home_halve`: Moving the right-hand counter left, halved.
* `home_loadLoop`: The loader's loop doubles once for each `1`.
* `home_load`: The loader computes `2 ^ n`.
* `home_print`: The printer writes `x` `1`s.
-/

namespace LeanBF

namespace Unary

open Function (update)

variable {cells : Cells} {b : Int} {ctl : Int → Nat}

/-- `,` stores the next input value, or `0` at the end of the input. -/
theorem home_read (cells : Cells) (z : Int) (T : Int → Nat) (i o : List Nat) :
    Home cells (atCell z [.read]) (T, i, o) (update T z (cells.store (i.headD 0)), i.tail, o) := by
  refine home_atCell (.cmd (congrArg some ?_) (.nil _))
  refine State.ext rfl (funext fun j => ?_) rfl rfl
  exact (Function.update_apply T z _ j).symm

/-- Adding the left-hand counter to the right-hand one. -/
theorem home_moveBack (hc : cells.HoldsBit) (hb : 0 ≤ b) (hcb : ctl b = 0) (hc0 : ctl 0 = 0)
    (i o : List Nat) : ∀ y x : Nat,
    Home cells (moveBack b) (tapeOf b ctl x y, i, o) (tapeOf b ctl (x + y) 0, i, o)
  | 0, x => home_while_zero ((tapeOf_left hb (by omega)).trans (if_neg (by omega)))
  | y + 1, x => by
      refine home_while_step ?_ (home_append (home_decLeft hc hb hc0 i o)
        (home_incRight hc hb hcb i o)) ?_
      · change tapeOf b ctl x (y + 1) (-1) ≠ 0
        rw [tapeOf_left hb (by omega), if_pos (by omega)]
        exact Nat.one_ne_zero
      · rw [show x + (y + 1) = x + 1 + y by omega]
        exact home_moveBack hc hb hcb hc0 i o y (x + 1)

/-- Moving the right-hand counter to the left-hand one, doubled. -/
theorem home_double (hc : cells.HoldsBit) (hb : 0 ≤ b) (hcb : ctl b = 0) (hc0 : ctl 0 = 0)
    (i o : List Nat) : ∀ x y : Nat,
    Home cells (whileCell (b + 1) (decRight b ++ (incLeft ++ incLeft)))
      (tapeOf b ctl x y, i, o) (tapeOf b ctl 0 (y + 2 * x), i, o)
  | 0, y => home_while_zero ((tapeOf_right (by omega)).trans (if_neg (by omega)))
  | x + 1, y => by
      refine home_while_step ?_ (home_append (home_decRight hc hb hcb i o)
        (home_append (home_incLeft hc hb hc0 i o) (home_incLeft hc hb hc0 i o))) ?_
      · change tapeOf b ctl (x + 1) y (b + 1) ≠ 0
        rw [tapeOf_right (by omega), if_pos (by omega)]
        exact Nat.one_ne_zero
      · rw [show y + 2 * (x + 1) = y + 1 + 1 + 2 * x by omega]
        exact home_double hc hb hcb hc0 i o x (y + 1 + 1)

/-- Moving the right-hand counter to the left-hand one, halved. -/
theorem home_halve (hc : cells.HoldsBit) (hb : 0 ≤ b) (hcb : ctl b = 0) (hc0 : ctl 0 = 0)
    (i o : List Nat) : ∀ x y : Nat,
    Home cells (whileCell (b + 1) (decRight b ++ (decRight b ++ incLeft)))
      (tapeOf b ctl (2 * x) y, i, o) (tapeOf b ctl 0 (y + x), i, o)
  | 0, y => home_while_zero ((tapeOf_right (by omega)).trans (if_neg (by omega)))
  | x + 1, y => by
      rw [show 2 * (x + 1) = 2 * x + 1 + 1 by omega]
      refine home_while_step ?_ (home_append (home_decRight hc hb hcb i o)
        (home_append (home_decRight hc hb hcb i o) (home_incLeft hc hb hc0 i o))) ?_
      · change tapeOf b ctl (2 * x + 1 + 1) y (b + 1) ≠ 0
        rw [tapeOf_right (by omega), if_pos (by omega)]
        exact Nat.one_ne_zero
      · rw [show y + (x + 1) = y + 1 + x by omega]
        exact home_halve hc hb hcb hc0 i o x (y + 1)

/-- The loader's loop, entered with the first of `n` `1`s already read: the
    counter doubles once for each. -/
theorem home_loadLoop (hc : cells.HoldsBit) {z : Int} (hz : 0 < z) (hzb : z < b) (o : List Nat) :
    ∀ n c : Nat, Home cells
      (whileCell z (atCell z [.dec_val] ++
        (whileCell (b + 1) (decRight b ++ (incLeft ++ incLeft)) ++
          (moveBack b ++ atCell z [.read]))))
      (tapeOf b (update (fun _ => 0) z (min n 1)) c 0, List.replicate (n - 1) 1, o)
      (tapeOf b (fun _ => 0) (c * 2 ^ n) 0, [], o)
  | 0, c => by
      rw [show min 0 1 = 0 from rfl, Function.update_eq_self_iff.mpr rfl, Nat.pow_zero, Nat.mul_one]
      refine home_while_zero ?_
      change tapeOf b (fun _ => 0) c 0 z = 0
      rw [tapeOf_control (by omega) (by omega)]
  | n + 1, c => by
      have hclr := home_clear hc (z := z)
        (T := tapeOf b (update (fun _ => 0) z (min (n + 1) 1)) c 0) ?_ (List.replicate n 1) o
      · rw [update_tapeOf (by omega) (by omega), Function.update_idem,
          Function.update_eq_self_iff.mpr rfl] at hclr
        have hread := home_read cells z (tapeOf b (fun _ => 0) (0 + (0 + 2 * c)) 0)
          (List.replicate n 1) o
        have hstore : cells.store ((List.replicate n 1).headD 0) = min n 1 := by
          cases n with
          | zero => exact hc.store_zero
          | succ n => exact hc.store_one.trans (by omega)
        rw [update_tapeOf (by omega) (by omega), hstore, List.tail_replicate] at hread
        refine home_while_step ?_ (home_append hclr
          (home_append (home_double hc (by omega) rfl rfl _ o c 0)
            (home_append (home_moveBack hc (by omega) rfl rfl _ o (0 + 2 * c) 0) hread))) ?_
        · change tapeOf b (update (fun _ => 0) z (min (n + 1) 1)) c 0 z ≠ 0
          rw [tapeOf_control (by omega) (by omega), Function.update_self]
          omega
        · rw [show c * 2 ^ (n + 1) = (0 + (0 + 2 * c)) * 2 ^ n by
            rw [Nat.pow_succ, Nat.zero_add, Nat.zero_add, Nat.mul_comm 2 c, Nat.mul_assoc,
              Nat.mul_comm 2]]
          exact home_loadLoop hc hz hzb o n (0 + (0 + 2 * c))
      · rw [tapeOf_control (by omega) (by omega), Function.update_self]
        omega

/-- The loader turns `n` `1`s of input into `2 ^ n`. -/
theorem home_load (hc : cells.HoldsBit) {z : Int} (hz : 0 < z) (hzb : z < b) (n : Nat)
    (o : List Nat) :
    Home cells (load b z) (tapeOf b (fun _ => 0) 0 0, List.replicate n 1, o)
      (tapeOf b (fun _ => 0) (2 ^ n) 0, [], o) := by
  have hread := home_read cells z (tapeOf b (fun _ => 0) (0 + 1) 0) (List.replicate n 1) o
  have hstore : cells.store ((List.replicate n 1).headD 0) = min n 1 := by
    cases n with
    | zero => exact hc.store_zero
    | succ n => exact hc.store_one.trans (by omega)
  rw [update_tapeOf (by omega) (by omega), hstore, List.tail_replicate] at hread
  have hloop := home_loadLoop hc hz hzb o n (0 + 1)
  rw [Nat.zero_add, Nat.one_mul] at hloop
  exact home_append (home_append (home_incRight hc (by omega) rfl _ o) hread) hloop

/-- The printer writes a `1` for each time `2 ^ x` halves. -/
theorem home_print (hc : cells.HoldsBit) (hb : 0 ≤ b) (hcb : ctl b = 0) (hc0 : ctl 0 = 0)
    (i : List Nat) : ∀ (x : Nat) (o : List Nat),
    Home cells (print b) (tapeOf b ctl (2 ^ x) 0, i, o)
      (tapeOf b ctl 1 0, i, List.replicate x 1 ++ o)
  | 0, o => home_while_zero ((tapeOf_right (by omega)).trans (if_neg (by omega)))
  | x + 1, o => by
      have hpos : 0 < 2 ^ x := Nat.two_pow_pos x
      have hcell : tapeOf b ctl (2 ^ (x + 1)) 0 (b + 2) = 1 := by
        rw [tapeOf_right (by omega), if_pos (by omega)]
      have hwrite : Home cells (atCell (b + 2) [.write]) (tapeOf b ctl (2 ^ (x + 1)) 0, i, o)
          (tapeOf b ctl (2 * 2 ^ x) 0, i, 1 :: o) := by
        refine home_atCell (.cmd (congrArg some ?_) (.nil _))
        refine State.ext rfl ?_ rfl (congrArg (· :: o) hcell)
        change tapeOf b ctl (2 ^ (x + 1)) 0 = tapeOf b ctl (2 * 2 ^ x) 0
        rw [Nat.pow_succ, Nat.mul_comm]
      have hback := home_moveBack hc hb hcb hc0 i (1 :: o) (0 + 2 ^ x) 0
      rw [Nat.zero_add, Nat.zero_add] at hback
      have hhalve := home_halve hc hb hcb hc0 i (1 :: o) (2 ^ x) 0
      rw [Nat.zero_add] at hhalve
      refine home_while_step ?_ (home_append hwrite (home_append hhalve hback)) ?_
      · change tapeOf b ctl (2 ^ (x + 1)) 0 (b + 2) ≠ 0
        rw [hcell]
        exact Nat.one_ne_zero
      · rw [List.replicate_succ', List.append_assoc]
        exact home_print hc hb hcb hc0 i x (1 :: o)

end Unary

end LeanBF
