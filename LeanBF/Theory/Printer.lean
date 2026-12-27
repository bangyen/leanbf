/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Loader

/-!
# Printing a Logarithm

The mirror of `Theory.Loader`. A compiled run of the universal program ends
with its result `x` on the tape as `2 ^ x`; this module gives the Brainfuck
suffix that recovers `x` and writes it.

The program is `>>->>[-]<<[-[-->+<]>[-<+>]>+<<]>>.`. It works on `2 ^ x - 1`
rather than `2 ^ x`, because that number reaches zero exactly when the
counting is done: `2 ^ (k + 1) - 1` is one more than twice `2 ^ k - 1`, so
each pass takes one off, halves what is left, and adds one to the count.

The cells are the loader's, `2` for the number, `3` for scratch and `4` for
the count, so the states are again `workState` and the loop that moves the
scratch back is the loader's `returnLoop`. A compiled run may leave anything
in cell `4`, so the count is cleared before use; no other cell is read.

## Main definitions

* `halveLoop`: The loop `[-->+<]`, draining a cell halved to its right.
* `logLoop`: The outer loop, counting the halvings.
* `printLog`: The whole printer.

## Theorems

* `parse_printLog`: `printLog` is what its source parses to.
* `runsTo_halveLoop`: The halve loop adds half its cell to the scratch.
* `runsTo_logLoop`: The outer loop counts the exponent.
* `runsTo_printLog`: From `2 ^ x` in cell `2`, the printer writes `x`.
-/

namespace LeanBF

/-- The loop `[-->+<]`, draining an even cell into half as much on its
    right. -/
def halveLoop : Program :=
  [.loop [.dec_val, .dec_val, .inc_ptr, .inc_val, .dec_ptr]]

/-- The loop `[-[-->+<]>[-<+>]>+<<]`, adding one to the count for each
    halving. -/
def logLoop : Program :=
  [.loop ([.dec_val] ++ halveLoop ++ [.inc_ptr] ++ returnLoop ++
    [.inc_ptr, .inc_val, .dec_ptr, .dec_ptr])]

/-- The printer: with `2 ^ x` in cell `2`, write `x`. -/
def printLog : Program :=
  [.inc_ptr, .inc_ptr, .dec_val, .inc_ptr, .inc_ptr] ++ Compiler.clearHere ++
    [.dec_ptr, .dec_ptr] ++ logLoop ++ [.inc_ptr, .inc_ptr, .write]

/-- `printLog` is exactly what its concrete syntax parses to. -/
theorem parse_printLog : parse ">>->>[-]<<[-[-->+<]>[-<+>]>+<<]>>." = printLog := by
  rfl

/-- The halve loop empties an even cell, adding half of it to the scratch
    cell. -/
theorem runsTo_halveLoop (s : State) (h b c : Nat) :
    RunsTo (halveLoop, workState s 2 (2 * h) b c) (workState s 2 0 (b + h) c) := by
  induction h generalizing b with
  | zero => exact RunsTo.step _ _ _ [] _ rfl (RunsTo.halt _)
  | succ h ih =>
    rw [show 2 * (h + 1) = 2 * h + 1 + 1 by ring]
    have hbody : runSeq [.dec_val, .dec_val, .inc_ptr, .inc_val, .dec_ptr]
        (workState s 2 (2 * h + 1 + 1) b c) = workState s 2 (2 * h) (b + 1) c := by
      refine State.ext rfl (funext fun i => ?_) rfl rfl
      simp only [runSeq, stepOne, State.decVal, State.incVal, State.modifyCell,
        State.incPtr, State.decPtr, workState]
      split_ifs <;> first | rfl | omega
    have hrun := runsTo_of_loopFree [.dec_val, .dec_val, .inc_ptr, .inc_val, .dec_ptr]
      (workState s 2 (2 * h + 1 + 1) b c) (by simp only [LoopFree, ne_eq, reduceCtorEq,
        not_false_eq_true, implies_true, and_self])
    rw [hbody] at hrun
    have hrest := ih (b + 1)
    rw [show b + 1 + h = b + (h + 1) by ring] at hrest
    exact RunsTo.step _ _ _ _ _ rfl (RunsTo_append halveLoop _ _ hrun hrest)

/-- The outer loop empties `2 ^ k - 1` and raises the count by `k`. -/
theorem runsTo_logLoop (s : State) (k c : Nat) :
    RunsTo (logLoop, workState s 2 (2 ^ k - 1) 0 c) (workState s 2 0 0 (c + k)) := by
  induction k generalizing c with
  | zero => exact RunsTo.step _ _ _ [] _ rfl (RunsTo.halt _)
  | succ k ih =>
    set w : Nat := 2 ^ k - 1 with hw
    rw [show 2 ^ (k + 1) - 1 = 2 * w + 1 by
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [pow_succ]; omega]
    have hhead : RunsTo ([.dec_val], workState s 2 (2 * w + 1) 0 c)
        (workState s 2 (2 * w) 0 c) := by
      have heq : runSeq [.dec_val] (workState s 2 (2 * w + 1) 0 c)
          = workState s 2 (2 * w) 0 c := by
        refine State.ext rfl (funext fun i => ?_) rfl rfl
        simp only [runSeq, stepOne, State.decVal, State.modifyCell, workState]
        split_ifs <;> rfl
      rw [← heq]
      exact runsTo_of_loopFree _ _ (by simp only [LoopFree, ne_eq, reduceCtorEq,
        not_false_eq_true, implies_true, and_self])
    have hhalve := runsTo_halveLoop s w 0 c
    have hright : RunsTo ([.inc_ptr], workState s 2 0 (0 + w) c)
        (workState s 3 0 (0 + w) c) := RunsTo.step _ _ _ [] _ rfl (RunsTo.halt _)
    have hreturn := runsTo_returnLoop s 0 (0 + w) c
    have hcount : RunsTo ([.inc_ptr, .inc_val, .dec_ptr, .dec_ptr],
        workState s 3 (0 + (0 + w)) 0 c) (workState s 2 w 0 (c + 1)) := by
      have heq : runSeq [.inc_ptr, .inc_val, .dec_ptr, .dec_ptr]
          (workState s 3 (0 + (0 + w)) 0 c) = workState s 2 w 0 (c + 1) := by
        refine State.ext rfl (funext fun i => ?_) rfl rfl
        simp only [runSeq, stepOne, State.incVal, State.modifyCell, State.incPtr,
          State.decPtr, workState]
        split_ifs <;> first | rfl | omega
      rw [← heq]
      exact runsTo_of_loopFree _ _ (by simp only [LoopFree, ne_eq, reduceCtorEq,
        not_false_eq_true, implies_true, and_self])
    have hbody := RunsTo_append _ _ _ (RunsTo_append _ _ _ (RunsTo_append _ _ _
      (RunsTo_append _ _ _ hhead hhalve) hright) hreturn) hcount
    have hrest := ih (c + 1)
    rw [show c + 1 + k = c + (k + 1) by ring] at hrest
    exact RunsTo.step _ _ _ _ _ rfl (RunsTo_append logLoop _ _ hbody hrest)

/-- With the pointer at `0`, `2 ^ x` in cell `2` and cell `3` clear, the
    printer halts having written exactly `x`. The other cells may hold
    anything: the count's cell is cleared first and the rest are not read. -/
theorem runsTo_printLog (s : State) (x : Nat) (hptr : s.ptr = 0)
    (h2 : s.tape 2 = 2 ^ x) (h3 : s.tape 3 = 0) :
    RunsTo (printLog, s) { workState s 4 0 0 x with output := x :: s.output } := by
  have hstart : RunsTo ([.inc_ptr, .inc_ptr, .dec_val, .inc_ptr, .inc_ptr], s)
      (workState s 4 (2 ^ x - 1) 0 (s.tape 4)) := by
    have heq : runSeq [.inc_ptr, .inc_ptr, .dec_val, .inc_ptr, .inc_ptr] s
        = workState s 4 (2 ^ x - 1) 0 (s.tape 4) := by
      refine State.ext ?_ (funext fun i => ?_) rfl rfl
      · simp only [runSeq, stepOne, State.decVal, State.modifyCell, State.incPtr, hptr,
          workState]
        rfl
      · simp only [runSeq, stepOne, State.decVal, State.modifyCell, State.incPtr, hptr,
          workState]
        by_cases hi2 : i = 2
        · rw [if_pos (by omega), if_pos hi2, hi2, h2]
        · rw [if_neg (by omega), if_neg hi2]
          by_cases hi3 : i = 3
          · rw [if_pos hi3, hi3, h3]
          · rw [if_neg hi3]
            by_cases hi4 : i = 4
            · rw [if_pos hi4, hi4]
            · rw [if_neg hi4]
    rw [← heq]
    exact runsTo_of_loopFree _ _ (by simp only [LoopFree, ne_eq, reduceCtorEq,
      not_false_eq_true, implies_true, and_self])
  have hclear : RunsTo (Compiler.clearHere, workState s 4 (2 ^ x - 1) 0 (s.tape 4))
      (workState s 4 (2 ^ x - 1) 0 0) := by
    have h := runsTo_clearHere (s.tape 4) (workState s 4 (2 ^ x - 1) 0 (s.tape 4)) rfl
    have heq : { workState s 4 (2 ^ x - 1) 0 (s.tape 4) with
        tape := fun i => if i = (workState s 4 (2 ^ x - 1) 0 (s.tape 4)).ptr then 0
          else (workState s 4 (2 ^ x - 1) 0 (s.tape 4)).tape i }
        = workState s 4 (2 ^ x - 1) 0 0 := by
      refine State.ext rfl (funext fun i => ?_) rfl rfl
      simp only [workState]
      split_ifs <;> first | rfl | omega
    rwa [heq] at h
  have hback : RunsTo ([.dec_ptr, .dec_ptr], workState s 4 (2 ^ x - 1) 0 0)
      (workState s 2 (2 ^ x - 1) 0 0) :=
    RunsTo.step _ _ _ _ _ rfl (RunsTo.step _ _ _ [] _ rfl (RunsTo.halt _))
  have hlog := runsTo_logLoop s x 0
  rw [Nat.zero_add] at hlog
  have hwrite : RunsTo ([.inc_ptr, .inc_ptr, .write], workState s 2 0 0 x)
      { workState s 4 0 0 x with output := x :: s.output } :=
    RunsTo.step _ _ _ _ _ rfl (RunsTo.step _ _ _ _ _ rfl
      (RunsTo.step _ _ _ [] _ rfl (RunsTo.halt _)))
  exact RunsTo_append _ _ _ (RunsTo_append _ _ _ (RunsTo_append _ _ _
    (RunsTo_append _ _ _ hstart hclear) hback) hlog) hwrite

end LeanBF
