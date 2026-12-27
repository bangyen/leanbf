/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.BodyLoop
import LeanBF.Theory.Completeness
import LeanBF.Theory.Equivalence

/-!
# Loading a Power of Two

A compiled Minsky program expects its counters already on the tape, and the
universal one expects its first counter to be a power of two. This module
gives the Brainfuck prefix that sets that up from a blank tape: `loadPower`
reads a number `m` and leaves exactly `simState` with first counter `2 ^ m`.

The program is `+>>+>>,[-<<[->++<]>[-<+>]>]<<<<`. Cell `0` is the running
flag, cell `2` accumulates the result from `1`, cell `3` is scratch and cell
`4` counts down from `m`. Each pass of the outer loop doubles the
accumulator: `[->++<]` drains it into the scratch cell two at a time, and
`[-<+>]` moves the scratch cell back.

Every state the loader passes through between its loops has the same shape,
which `loaderState` names, so each loop is one lemma from a `loaderState` to
another and `RunsTo_append` chains them.

## Main definitions

* `loaderState`: The tape during loading, by pointer and three cells.
* `doubleLoop`: The loop `[->++<]`, draining a cell doubled to its right.
* `returnLoop`: The loop `[-<+>]`, draining a cell to its left.
* `powerLoop`: The outer loop, doubling the accumulator once per unit.
* `loadPower`: The whole loader.

## Theorems

* `parse_loadPower`: `loadPower` is what its source parses to.
* `runsTo_doubleLoop`: The double loop adds twice its cell to the scratch.
* `runsTo_returnLoop`: The return loop moves the scratch to the accumulator.
* `runsTo_powerLoop`: The outer loop multiplies by a power of two.
* `runsTo_loadPower`: The loader reaches the simulating state for `2 ^ m`.
* `halts_append_iff`: A prefix that halts can be dropped from a halting
  question.
* `halts_loadPower_iff`: Loading the counter from input preserves halting.
-/

namespace LeanBF

/-- The loader's state between loops: pointer `p`, the running flag set,
    accumulator `a`, scratch `b`, countdown `c`, and the input consumed. -/
def loaderState (p : Int) (a b c : Nat) : State where
  ptr := p
  tape := fun i =>
    if i = 0 then 1 else if i = 2 then a else if i = 3 then b else if i = 4 then c else 0
  input := []
  output := []

/-- The loop `[->++<]`, draining a cell into twice as much on its right. -/
def doubleLoop : Program :=
  [.loop [.dec_val, .inc_ptr, .inc_val, .inc_val, .dec_ptr]]

/-- The loop `[-<+>]`, draining a cell into its left neighbour. -/
def returnLoop : Program :=
  [.loop [.dec_val, .dec_ptr, .inc_val, .inc_ptr]]

/-- The loop `[-<<[->++<]>[-<+>]>]`, doubling the accumulator once per unit
    of the countdown. -/
def powerLoop : Program :=
  [.loop ([.dec_val, .dec_ptr, .dec_ptr] ++ doubleLoop ++ [.inc_ptr] ++
    returnLoop ++ [.inc_ptr])]

/-- The loader: from a blank tape, read `m` and leave `2 ^ m` in cell `2` with
    the running flag set and every other cell clear. -/
def loadPower : Program :=
  [.inc_val, .inc_ptr, .inc_ptr, .inc_val, .inc_ptr, .inc_ptr, .read] ++
    powerLoop ++ [.dec_ptr, .dec_ptr, .dec_ptr, .dec_ptr]

/-- `loadPower` is exactly what its concrete syntax parses to. -/
theorem parse_loadPower : parse "+>>+>>,[-<<[->++<]>[-<+>]>]<<<<" = loadPower := by
  rfl

/-- The double loop empties the accumulator, adding twice it to the scratch
    cell. -/
theorem runsTo_doubleLoop (a b c : Nat) :
    RunsTo (doubleLoop, loaderState 2 a b c) (loaderState 2 0 (b + 2 * a) c) := by
  induction a generalizing b with
  | zero => exact RunsTo.step _ _ _ [] _ rfl (RunsTo.halt _)
  | succ a ih =>
    have hbody : runSeq [.dec_val, .inc_ptr, .inc_val, .inc_val, .dec_ptr]
        (loaderState 2 (a + 1) b c) = loaderState 2 a (b + 2) c := by
      refine State.ext rfl (funext fun i => ?_) rfl rfl
      simp only [runSeq, stepOne, State.decVal, State.incVal, State.modifyCell,
        State.incPtr, State.decPtr, loaderState]
      split_ifs <;> omega
    have hrun := runsTo_of_loopFree [.dec_val, .inc_ptr, .inc_val, .inc_val, .dec_ptr]
      (loaderState 2 (a + 1) b c) (by simp only [LoopFree, ne_eq, reduceCtorEq,
        not_false_eq_true, implies_true, and_self])
    rw [hbody] at hrun
    have hrest := ih (b + 2)
    rw [show b + 2 + 2 * a = b + 2 * (a + 1) by ring] at hrest
    exact RunsTo.step _ _ _ _ _ rfl (RunsTo_append doubleLoop _ _ hrun hrest)

/-- The return loop empties the scratch cell into the accumulator. -/
theorem runsTo_returnLoop (a b c : Nat) :
    RunsTo (returnLoop, loaderState 3 a b c) (loaderState 3 (a + b) 0 c) := by
  induction b generalizing a with
  | zero => exact RunsTo.step _ _ _ [] _ rfl (RunsTo.halt _)
  | succ b ih =>
    have hbody : runSeq [.dec_val, .dec_ptr, .inc_val, .inc_ptr]
        (loaderState 3 a (b + 1) c) = loaderState 3 (a + 1) b c := by
      refine State.ext rfl (funext fun i => ?_) rfl rfl
      simp only [runSeq, stepOne, State.decVal, State.incVal, State.modifyCell,
        State.incPtr, State.decPtr, loaderState]
      split_ifs <;> omega
    have hrun := runsTo_of_loopFree [.dec_val, .dec_ptr, .inc_val, .inc_ptr]
      (loaderState 3 a (b + 1) c) (by simp only [LoopFree, ne_eq, reduceCtorEq,
        not_false_eq_true, implies_true, and_self])
    rw [hbody] at hrun
    have hrest := ih (a + 1)
    rw [show a + 1 + b = a + (b + 1) by ring] at hrest
    exact RunsTo.step _ _ _ _ _ rfl (RunsTo_append returnLoop _ _ hrun hrest)

/-- The outer loop doubles the accumulator once per unit of the countdown. -/
theorem runsTo_powerLoop (a c : Nat) :
    RunsTo (powerLoop, loaderState 4 a 0 c) (loaderState 4 (a * 2 ^ c) 0 0) := by
  induction c generalizing a with
  | zero =>
    rw [pow_zero, Nat.mul_one]
    exact RunsTo.step _ _ _ [] _ rfl (RunsTo.halt _)
  | succ c ih =>
    have hhead : RunsTo ([.dec_val, .dec_ptr, .dec_ptr], loaderState 4 a 0 (c + 1))
        (loaderState 2 a 0 c) := by
      have heq : runSeq [.dec_val, .dec_ptr, .dec_ptr] (loaderState 4 a 0 (c + 1))
          = loaderState 2 a 0 c := by
        refine State.ext rfl (funext fun i => ?_) rfl rfl
        simp only [runSeq, stepOne, State.decVal, State.modifyCell, State.decPtr, loaderState]
        split_ifs <;> omega
      rw [← heq]
      exact runsTo_of_loopFree _ _ (by simp only [LoopFree, ne_eq, reduceCtorEq,
        not_false_eq_true, implies_true, and_self])
    have hdouble := runsTo_doubleLoop a 0 c
    have hright : RunsTo ([.inc_ptr], loaderState 2 0 (0 + 2 * a) c)
        (loaderState 3 0 (0 + 2 * a) c) := RunsTo.step _ _ _ [] _ rfl (RunsTo.halt _)
    have hreturn := runsTo_returnLoop 0 (0 + 2 * a) c
    have hlast : RunsTo ([.inc_ptr], loaderState 3 (0 + (0 + 2 * a)) 0 c)
        (loaderState 4 (0 + (0 + 2 * a)) 0 c) := RunsTo.step _ _ _ [] _ rfl (RunsTo.halt _)
    have hbody := RunsTo_append _ _ _ (RunsTo_append _ _ _ (RunsTo_append _ _ _
      (RunsTo_append _ _ _ hhead hdouble) hright) hreturn) hlast
    have hrest := ih (0 + (0 + 2 * a))
    rw [show (0 + (0 + 2 * a)) * 2 ^ c = a * 2 ^ (c + 1) by ring] at hrest
    exact RunsTo.step _ _ _ _ _ rfl (RunsTo_append powerLoop _ _ hbody hrest)

/-- From a blank tape with input `m`, the loader halts in exactly the state
    simulating a Minsky machine about to start on `(2 ^ m, 0)`. -/
theorem runsTo_loadPower (m : Nat) :
    RunsTo (loadPower, { State.mkEmpty with input := [m] })
      (simState { pc := 0, c1 := 2 ^ m, c2 := 0 }) := by
  have hread : RunsTo ([.inc_val, .inc_ptr, .inc_ptr, .inc_val, .inc_ptr, .inc_ptr, .read],
      { State.mkEmpty with input := [m] }) (loaderState 4 1 0 m) := by
    have heq : runSeq [.inc_val, .inc_ptr, .inc_ptr, .inc_val, .inc_ptr, .inc_ptr, .read]
        { State.mkEmpty with input := [m] } = loaderState 4 1 0 m := by
      refine State.ext rfl (funext fun i => ?_) rfl rfl
      simp only [runSeq, stepOne, State.incVal, State.modifyCell, State.incPtr,
        State.mkEmpty, loaderState]
      split_ifs <;> omega
    rw [← heq]
    exact runsTo_of_loopFree _ _ (by simp only [LoopFree, ne_eq, reduceCtorEq,
      not_false_eq_true, implies_true, and_self])
  have hback : RunsTo ([.dec_ptr, .dec_ptr, .dec_ptr, .dec_ptr],
      loaderState 4 (1 * 2 ^ m) 0 0) (simState { pc := 0, c1 := 2 ^ m, c2 := 0 }) := by
    have heq : runSeq [.dec_ptr, .dec_ptr, .dec_ptr, .dec_ptr]
        (loaderState 4 (1 * 2 ^ m) 0 0) = simState { pc := 0, c1 := 2 ^ m, c2 := 0 } := by
      refine State.ext rfl (funext fun i => ?_) rfl rfl
      simp only [runSeq, stepOne, State.decPtr, loaderState, simState, Nat.one_mul]
      split_ifs <;> first | rfl | omega
    rw [← heq]
    exact runsTo_of_loopFree _ _ (by simp only [LoopFree, ne_eq, reduceCtorEq,
      not_false_eq_true, implies_true, and_self])
  exact RunsTo_append _ _ _ (RunsTo_append _ _ _ hread (runsTo_powerLoop 1 m)) hback

/-- When a prefix runs to `s'`, the whole program halts exactly when the rest
    halts from `s'`. -/
theorem halts_append_iff {A : Program} (B : Program) {s s' : State}
    (h : RunsTo (A, s) s') : halts (A ++ B) s ↔ halts B s' := by
  have hiff : ∀ (P : Program) (u : State), halts P u ↔ ∃ t, RunsTo (P, u) t := by
    intro P u
    constructor
    · rintro ⟨n, hn⟩
      exact RunsTo_of_haltsWithin n P u hn
    · rintro ⟨t, ht⟩
      rcases run_of_RunsTo (P, u) t ht with ⟨n, _, hsteps⟩
      exact ⟨n + 1, by unfold haltsWithin; rw [hsteps]; exact Nat.lt_succ_self n⟩
  rw [hiff, hiff]
  constructor
  · rintro ⟨t, ht⟩
    rcases runsTo_append_factor _ t ht A B s rfl with ⟨u, hA, hB⟩
    rw [runsTo_deterministic _ _ _ h hA]
    exact ⟨t, hB⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, RunsTo_append B s' t h ht⟩

/-- A program started by `loadPower` on a blank tape with input `m` halts
    exactly when it halts from the simulating state holding `2 ^ m`. -/
theorem halts_loadPower_iff (B : Program) (m : Nat) :
    halts (loadPower ++ B) { State.mkEmpty with input := [m] } ↔
      halts B (simState { pc := 0, c1 := 2 ^ m, c2 := 0 }) :=
  halts_append_iff B (runsTo_loadPower m)

end LeanBF
