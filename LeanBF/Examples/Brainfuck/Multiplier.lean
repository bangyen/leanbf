/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.Cells
import LeanBF.Theory.Determinism
import LeanBF.Theory.Row

/-!
# Multiplier

The program `,>,<[->[->+>+<<]>>[-<<+>>]<<<]>>.`, which reads two numbers and
writes their product. The first counts the rounds of a loop, and each round
adds the second to a total. Adding a cell empties it, so each round copies the
second number to the total and to a spare cell, and then moves the spare back.

The cells in order are the rounds to go, the second number, the total and the
spare. As with `Examples.adder`, the product comes out the way the cells
add: exactly with unbounded cells, and modulo `256` with bytes.

## Main definitions

* `multiplyRound`: One round, after the count goes down.
* `multiplier`: The program, as a sequence of blocks.

## Theorems

* `parse_multiplier`: It is what the source above parses to.
* `bigStep_multiplyRound`: One round adds the second number to the total.
* `bigStep_multiplyLoop`: The rounds together write the product.
* `bigStep_multiplier`: What the program writes, with any cells.
* `multiplier_runs`: With unbounded cells it writes the product.
* `multiplier_runs_byte`: With bytes it writes the product modulo `256`.
* `multiplier_output`: It writes nothing else.
-/

namespace LeanBF.Examples

open LeanBF
open LeanBF.Compiler (movePtr)

/-- Add the second cell to the third, keeping it, by way of the fourth. Starts
    and ends at the first cell. -/
def multiplyRound : Program :=
  movePtr 0 1 ++ (copyTo 1 2 ++ (movePtr 1 3 ++ (moveTo (-2) ++ movePtr 3 0)))

/-- The multiplier, as a sequence of blocks. -/
def multiplier : Program :=
  [.read] ++ (movePtr 0 1 ++ ([.read] ++ (movePtr 1 0 ++
    ([.loop ([.dec_val] ++ multiplyRound)] ++ (movePtr 0 2 ++ [.write])))))

/-- The multiplier is what its source parses to. -/
theorem parse_multiplier : parse ",>,<[->[->+>+<<]>>[-<<+>>]<<<]>>." = multiplier := by
  rfl

/-- One round applies `+` to the total `b` times and puts `b` back. -/
theorem bigStep_multiplyRound {cells : Cells} {b : Nat} (hdown : cells.CountsDown b)
    (hup : cells.incr^[b] 0 = b) (left : Int → Nat) (base : Int) (n c : Nat) (i o : List Nat) :
    BigStep cells multiplyRound ⟨base + (0 : Nat), row left base [n, b, c, 0], i, o⟩
      ⟨base + (0 : Nat), row left base [n, b, cells.incr^[b] c, 0], i, o⟩ :=
  bigStep_append (row_go i o 0 1 rfl) <|
  bigStep_append (row_copyTo (l := [n, b, c, 0]) (n := 1) (m := 2) (k := 3) i o rfl rfl
    (by omega) (by omega) (by omega) (Nat.lt_of_sub_eq_succ rfl) (Nat.lt_of_sub_eq_succ rfl)
    (Nat.lt_of_sub_eq_succ rfl) hdown rfl hup) <|
  bigStep_append (row_go i o 1 3 rfl) <|
  bigStep_append (row_moveTo (l := [n, 0, cells.incr^[b] c, b]) (n := 3) (m := 1) i o rfl (by omega)
    (Nat.lt_of_sub_eq_succ rfl) (Nat.lt_of_sub_eq_succ rfl) hdown hup) <|
  row_go i o 3 0 rfl

/-- The loop applies `+` to an empty total `x * y` times. -/
theorem bigStep_multiplyLoop {cells : Cells} {x y : Nat} (hx : cells.CountsDown x)
    (hy : cells.CountsDown y) (hup : cells.incr^[y] 0 = y) (left : Int → Nat) (base : Int)
    (i o : List Nat) :
    BigStep cells [.loop ([.dec_val] ++ multiplyRound)]
      ⟨base + (0 : Nat), row left base [x, y, 0, 0], i, o⟩
      ⟨base + (0 : Nat), row left base [0, y, cells.incr^[x * y] 0, 0], i, o⟩ := by
  -- With `n` rounds to go, the other `x - n` have each added `y`.
  have hloop := bigStep_countLoop (cells := cells) (body := [.dec_val] ++ multiplyRound)
    (fun n => ⟨base + (0 : Nat), row left base [n, y, cells.incr^[(x - n) * y] 0, 0], i, o⟩)
    (row_apply _ _ _ 0) x fun m hm => by
      refine ⟨fun h => Nat.succ_ne_zero m ((row_apply _ _ _ 0).symm.trans h),
        bigStep_append (row_dec
          (l := [m + 1, y, cells.incr^[(x - (m + 1)) * y] 0, 0]) (n := 0) i o (Nat.succ_pos 3)
          (hx m hm)) ?_⟩
      have hround := bigStep_multiplyRound hy hup left base m
        (cells.incr^[(x - (m + 1)) * y] 0) i o
      rwa [← Function.iterate_add_apply, show y + (x - (m + 1)) * y = (x - m) * y by
        rw [show x - m = x - (m + 1) + 1 by omega, Nat.succ_mul, Nat.add_comm]] at hround
  dsimp only at hloop
  rwa [Nat.sub_self, Nat.zero_mul] at hloop

/-- With any cells, the multiplier applies `+` to zero as many times as the
    product of the numbers it stored, and writes the result. -/
theorem bigStep_multiplier {cells : Cells} (a b : Nat)
    (ha : cells.CountsDown (cells.store a)) (hb : cells.CountsDown (cells.store b))
    (hup : cells.incr^[cells.store b] 0 = cells.store b) :
    ∃ t, BigStep cells multiplier { State.mkEmpty with input := [a, b] } t ∧
      t.output = [cells.incr^[cells.store a * cells.store b] 0] := by
  generalize hx : cells.store a = x at ha
  generalize hy : cells.store b = y at hb hup
  have hloop := bigStep_multiplyLoop ha hb hup (fun _ => 0) 0 [] []
  have hstart : (⟨0 + (0 : Nat), row (fun _ => 0) 0 [0, 0, 0, 0], [a, b], []⟩ : State) =
      { State.mkEmpty with input := [a, b] } :=
    State.ext rfl (row_blank 0 4) rfl rfl
  rw [← hstart]
  exact ⟨_, bigStep_append
    (row_read (l := [0, 0, 0, 0]) (n := 0) [a, b] [] (Nat.succ_pos 3) hx) <|
    bigStep_append (row_go _ _ 0 1 rfl) <|
    bigStep_append (row_read (l := [x, 0, 0, 0]) (n := 1) [b] []
      (Nat.lt_of_sub_eq_succ rfl) hy) <|
    bigStep_append (row_go _ _ 1 0 rfl) <| bigStep_append hloop <|
    bigStep_append (row_go _ _ 0 2 rfl) (row_write _ _ 2), rfl⟩

/-- With unbounded cells the multiplier halts and writes the product. -/
theorem multiplier_runs (a b : Nat) :
    ∃ t, RunsTo (multiplier, { State.mkEmpty with input := [a, b] }) t ∧
      t.output = [a * b] := by
  have hup : ∀ n, Cells.unbounded.incr^[n] 0 = n := fun n =>
    (iterate_incr_unbounded 0 n).trans (Nat.zero_add n)
  rcases bigStep_multiplier a b (countsDown_unbounded a) (countsDown_unbounded b) (hup b) with
    ⟨t, ht, hout⟩
  refine ⟨t, (runsToWith_unbounded_iff _ _).mp (bigStep_iff_runsToWith.mp ht), ?_⟩
  rw [hout, hup]
  rfl

/-- With 8-bit cells the multiplier halts and writes the product modulo
    `256`. -/
theorem multiplier_runs_byte (a b : Nat) :
    ∃ t, RunsToWith .byte (multiplier, { State.mkEmpty with input := [a, b] }) t ∧
      t.output = [(a * b) % 256] := by
  have hlt : ∀ n, Cells.byte.store n < 256 := fun n => Nat.mod_lt n (by omega)
  have hup : ∀ n, Cells.byte.incr^[n] 0 = n % 256 := fun n =>
    (iterate_incr_byte (by omega) n).trans (by rw [Nat.zero_add])
  rcases bigStep_multiplier a b (countsDown_byte (hlt a)) (countsDown_byte (hlt b))
    ((hup _).trans (Nat.mod_eq_of_lt (hlt b))) with ⟨t, ht, hout⟩
  refine ⟨t, bigStep_iff_runsToWith.mp ht, ?_⟩
  rw [hout, hup]
  exact congrArg (fun x => [x]) (Nat.mul_mod a b 256).symm

/-- The product is all the multiplier can write. -/
theorem multiplier_output (a b : Nat) (t : State)
    (h : RunsTo (multiplier, { State.mkEmpty with input := [a, b] }) t) :
    t.output = [a * b] := by
  rcases multiplier_runs a b with ⟨t', ht', hout⟩
  rw [runsTo_deterministic _ _ _ h ht']
  exact hout

end LeanBF.Examples
