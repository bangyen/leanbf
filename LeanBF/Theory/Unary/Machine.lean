/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Unary.Tape

/-!
# One Pass Is One Step

The main loop of a program from `Core.UnaryCompiler` simulates its two-counter
machine exactly. At the top of the loop the tape is `loopTape`: the flags say
which instruction is next and the rows of `1`s are the counters. One pass
takes the tape for a state to the tape for its successor, and a pass on `halt`
clears the running cell.

Because a pass is one step and no more, both directions follow by induction
on a run: `home_loop` on the machine's, and `runsTo_of_loop` on the
program's.

## Main definitions

* `midCtl`: Control cells with only the running cell set.
* `nextCtl`: The running cell and the next instruction's flag.
* `pcCtl`: The running cell and the current instruction's flag.
* `loopTape`: The tape at the top of the loop, for a machine state.
* `stopTape`: The tape once the machine has stopped.

## Theorems

* `home_branch_zero`: A branch on a zero cell.
* `home_branch_one`: A branch on a cell holding `1`.
* `home_jump`: Choosing the next instruction.
* `home_instrBlock`: An instruction's block does what the instruction does.
* `home_dispatch_none`: With no flag set, nothing runs.
* `home_dispatch`: With one flag set, that instruction runs.
* `home_advanceFlags_none`: With no next flag, nothing moves.
* `home_advanceFlags`: The next flag becomes the current one.
* `stopTape_control`: Once stopped, every control cell is zero.
* `step_eq_stepInstr`: A machine step is its instruction's effect.
* `loopTape_flags`: What a pass over the loop starts with.
* `home_pass`: One pass is one step.
* `home_pass_halt`: A pass on `halt` stops the loop.
* `loopTape_running`: The loop runs while there is an instruction to run.
* `home_loop`: If the machine halts, so does the loop, with its counters.
* `runsTo_of_loop`: If the loop halts, so does the machine.
* `home_start`: Setting the machine running.
-/

namespace LeanBF

namespace Unary

open Compiler (movePtr)
open Function (update)

variable {cells : Cells}

/-- A branch on a zero cell runs the first block, on the tape as it was. -/
theorem home_branch_zero (hc : cells.HoldsBit) {h x y e : Int} {zero nonzero : Program}
    {T : Int → Nat} {i o : List Nat} {r : (Int → Nat) × List Nat × List Nat}
    (hhe : h ≠ e) (hxe : x ≠ e) (hye : y ≠ e)
    (hh : T h = 0) (hx : T x = 0) (hy : T y = 0) (he : T e = 0)
    (hzero : Home cells zero (T, i, o) r) (hr : r.1 e = 0) :
    Home cells (branch h x y e zero nonzero) (T, i, o) r := by
  have hne : ∀ j, j ≠ e → update T e 1 j = T j := fun j hj => Function.update_of_ne hj _ _
  have hback : update (update T e 1) e 0 = T := by
    rw [Function.update_idem, ← he, Function.update_eq_self]
  have hclr := home_clear hc (z := e) (T := update T e 1) (Function.update_self _ _ _) i o
  rw [hback] at hclr
  refine home_append (home_append (home_append (home_append (home_set hc he i o)
    (home_while_zero ?_)) (home_while_zero ?_)) (home_while_zero ?_))
    (home_while_once ?_ (home_append hclr hzero) hr)
  · exact (hne h hhe).trans hh
  · exact (hne y hye).trans hy
  · exact (hne x hxe).trans hx
  · change update T e 1 e ≠ 0
    rw [Function.update_self]
    exact Nat.one_ne_zero

/-- A branch on a cell holding `1` runs the second block, on the tape as it
    was. -/
theorem home_branch_one (hc : cells.HoldsBit) {h x y e : Int} {zero nonzero : Program}
    {T : Int → Nat} {i o : List Nat} {r : (Int → Nat) × List Nat × List Nat}
    (hhx : h ≠ x) (hhy : h ≠ y) (hhe : h ≠ e) (hxy : x ≠ y) (hxe : x ≠ e) (hye : y ≠ e)
    (hh : T h = 1) (hx : T x = 0) (hy : T y = 0) (he : T e = 0)
    (hone : Home cells nonzero (T, i, o) r) (hrx : r.1 x = 0) (hre : r.1 e = 0) :
    Home cells (branch h x y e zero nonzero) (T, i, o) r := by
  -- The tapes in turn: `e` set; `h` moved to `x` and `y`; `h` put back.
  let T₁ := update T e 1
  let T₂ := update (update (update T₁ h 0) x 1) y 1
  let T₃ := update T₁ x 1
  have h₁ : ∀ j, j ≠ e → T₁ j = T j := fun j hj => Function.update_of_ne hj _ _
  have hcopy : Home cells (atCell h [.dec_val] ++ (atCell x [.inc_val] ++ atCell y [.inc_val]))
      (T₁, i, o) (T₂, i, o) := by
    refine home_append (home_clear hc ((h₁ h hhe).trans hh) i o)
      (home_append (home_set hc ?_ i o) (home_set hc ?_ i o))
    · rw [Function.update_of_ne hhx.symm, h₁ x hxe, hx]
    · rw [Function.update_of_ne hxy.symm, Function.update_of_ne hhy.symm, h₁ y hye, hy]
  have hT₂h : T₂ h = 0 := by
    change update (update (update T₁ h 0) x 1) y 1 h = 0
    rw [Function.update_of_ne hhy, Function.update_of_ne hhx, Function.update_self]
  have hT₂y : T₂ y = 1 := Function.update_self _ _ _
  have hrestore : Home cells (atCell y [.dec_val] ++ atCell h [.inc_val])
      (T₂, i, o) (T₃, i, o) := by
    have hT₃ : update (update T₂ y 0) h 1 = T₃ := by
      funext j
      change update (update (update (update (update T₁ h 0) x 1) y 1) y 0) h 1 j =
        update T₁ x 1 j
      rcases eq_or_ne j h with rfl | hjh
      · rw [Function.update_self, Function.update_of_ne hhx, h₁ j hhe, hh]
      rw [Function.update_of_ne hjh]
      rcases eq_or_ne j y with rfl | hjy
      · rw [Function.update_self, Function.update_of_ne hxy.symm, h₁ j hye, hy]
      rw [Function.update_of_ne hjy, Function.update_of_ne hjy]
      rcases eq_or_ne j x with rfl | hjx
      · rw [Function.update_self, Function.update_self]
      rw [Function.update_of_ne hjx, Function.update_of_ne hjx, Function.update_of_ne hjh]
    rw [← hT₃]
    refine home_append (home_clear hc hT₂y i o) (home_set hc ?_ i o)
    rw [Function.update_of_ne hhy, hT₂h]
  have hT₃x : T₃ x = 1 := Function.update_self _ _ _
  have hT₃y : T₃ y = 0 := by
    change update T₁ x 1 y = 0
    rw [Function.update_of_ne hxy.symm, h₁ y hye, hy]
  have htidy : Home cells (atCell x [.dec_val] ++ (atCell e [.dec_val] ++ nonzero))
      (T₃, i, o) r := by
    have hT : update (update T₃ x 0) e 0 = T := by
      change update (update (update (update T e 1) x 1) x 0) e 0 = T
      rw [Function.update_idem, Function.update_comm hxe, Function.update_idem, ← he,
        Function.update_eq_self, he, ← hx, Function.update_eq_self]
    have hclr := home_clear hc (z := e) (T := update T₃ x 0) ?_ i o
    · rw [hT] at hclr
      exact home_append (home_clear hc hT₃x i o) (home_append hclr hone)
    · change update (update (update T e 1) x 1) x 0 e = 1
      rw [Function.update_of_ne hxe.symm, Function.update_of_ne hxe.symm, Function.update_self]
  refine home_append (home_append (home_append (home_append (home_set hc he i o)
    (home_while_once ?_ hcopy hT₂h)) (home_while_once ?_ hrestore hT₃y))
    (home_while_once ?_ htidy hrx)) (home_while_zero hre)
  · change T₁ h ≠ 0
    rw [h₁ h hhe, hh]
    exact Nat.one_ne_zero
  · change T₂ y ≠ 0
    rw [hT₂y]
    exact Nat.one_ne_zero
  · change T₃ x ≠ 0
    rw [hT₃x]
    exact Nat.one_ne_zero

/-- Control cells with only the running cell set. -/
def midCtl : Int → Nat := fun j => if j = 1 then 1 else 0

/-- The running cell and the flag for `n` as the next instruction, or nothing
    if there is no instruction `n`. -/
def nextCtl (k n : Nat) : Int → Nat :=
  fun j => if n < k ∧ (j = 1 ∨ j = 2 + k + n) then 1 else 0

/-- The running cell and the flag for `n` as the current instruction, or
    nothing if there is no instruction `n`. -/
def pcCtl (k n : Nat) : Int → Nat := fun j => if n < k ∧ (j = 1 ∨ j = 2 + n) then 1 else 0

/-- Choosing the next instruction, or stopping. -/
theorem home_jump (hc : cells.HoldsBit) (k n x y : Nat) (i o : List Nat) :
    Home cells (jump k n) (tapeOf (base k) midCtl x y, i, o)
      (tapeOf (base k) (nextCtl k n) x y, i, o) := by
  unfold jump base
  by_cases h : n < k
  · rw [if_pos h]
    have hs := home_set hc (z := 2 + k + n) (T := tapeOf (5 + 2 * k) midCtl x y) ?_ i o
    · rw [update_tapeOf (by omega) (by omega)] at hs
      have hctl : update midCtl (2 + k + n) 1 = nextCtl k n := by
        funext j
        unfold midCtl nextCtl
        rw [Function.update_apply]
        split_ifs <;> first | rfl | omega
      rwa [hctl] at hs
    · rw [tapeOf_control (by omega) (by omega)]
      exact if_neg (by omega)
  · rw [if_neg h]
    have hs := home_clear hc (z := 1) (T := tapeOf (5 + 2 * k) midCtl x y) ?_ i o
    · rw [update_tapeOf (by omega) (by omega)] at hs
      have hctl : update midCtl 1 0 = nextCtl k n := by
        funext j
        unfold midCtl nextCtl
        rw [Function.update_apply]
        split_ifs <;> first | rfl | omega
      rwa [hctl] at hs
    · rw [tapeOf_control (by omega) (by omega)]
      rfl

/-- An instruction's block does what the instruction does to the counters,
    and flags the instruction that comes next. -/
theorem home_instrBlock (hc : cells.HoldsBit) (k : Nat) (instr : Minsky.Instruction)
    (hne : instr ≠ .halt) (s : Minsky.State) (i o : List Nat) :
    Home cells (instrBlock k instr) (tapeOf (base k) midCtl s.c1 s.c2, i, o)
      (tapeOf (base k) (nextCtl k (Minsky.stepInstr instr s).pc)
        (Minsky.stepInstr instr s).c1 (Minsky.stepInstr instr s).c2, i, o) := by
  have hb : 0 ≤ base k := by unfold base; omega
  have hmb : midCtl (base k) = 0 := if_neg (by unfold base; omega)
  have hm0 : midCtl 0 = 0 := rfl
  -- The three cells a branch works with are clear before it and after it.
  have hmid : ∀ (q : Int) (x y : Nat), 2 ≤ q → q ≤ base k →
      tapeOf (base k) midCtl x y q = 0 := fun q x y h h' => by
    rw [tapeOf_control (by omega) h']
    exact if_neg (by omega)
  have hnext : ∀ (n : Nat) (q : Int) (x y : Nat), 2 + 2 * (k : Int) ≤ q → q ≤ base k →
      tapeOf (base k) (nextCtl k n) x y q = 0 := fun n q x y h h' => by
    rw [tapeOf_control (by omega) h']
    exact if_neg (by omega)
  have hbase : base k = 5 + 2 * k := rfl
  rcases s with ⟨pc, x, y⟩
  cases instr with
  | halt => exact absurd rfl hne
  | inc1 n => exact home_append (home_incRight hc hb hmb i o) (home_jump hc k n _ _ i o)
  | inc2 n => exact home_append (home_incLeft hc hb hm0 i o) (home_jump hc k n _ _ i o)
  | jzdec1 z n =>
      cases x with
      | zero =>
          refine home_branch_zero hc (by omega) (by omega) (by omega) ?_
            (hmid _ _ _ (by omega) (by omega)) (hmid _ _ _ (by omega) (by omega))
            (hmid _ _ _ (by omega) (by omega)) (home_jump hc k z _ _ i o)
            (hnext _ _ _ _ (by omega) (by omega))
          change tapeOf (base k) midCtl 0 y (base k + 1) = 0
          rw [tapeOf_right (by omega), if_neg (by omega)]
      | succ x =>
          refine home_branch_one hc (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) ?_
            (hmid _ _ _ (by omega) (by omega)) (hmid _ _ _ (by omega) (by omega))
            (hmid _ _ _ (by omega) (by omega))
            (home_append (home_decRight hc hb hmb i o) (home_jump hc k n _ _ i o))
            (hnext _ _ _ _ (by omega) (by omega)) (hnext _ _ _ _ (by omega) (by omega))
          change tapeOf (base k) midCtl (x + 1) y (base k + 1) = 1
          rw [tapeOf_right (by omega), if_pos (by omega)]
  | jzdec2 z n =>
      cases y with
      | zero =>
          refine home_branch_zero hc (by omega) (by omega) (by omega) ?_
            (hmid _ _ _ (by omega) (by omega)) (hmid _ _ _ (by omega) (by omega))
            (hmid _ _ _ (by omega) (by omega)) (home_jump hc k z _ _ i o)
            (hnext _ _ _ _ (by omega) (by omega))
          change tapeOf (base k) midCtl x 0 (-1) = 0
          rw [tapeOf_left hb (by omega), if_neg (by omega)]
      | succ y =>
          refine home_branch_one hc (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) ?_
            (hmid _ _ _ (by omega) (by omega)) (hmid _ _ _ (by omega) (by omega))
            (hmid _ _ _ (by omega) (by omega))
            (home_append (home_decLeft hc hb hm0 i o) (home_jump hc k n _ _ i o))
            (hnext _ _ _ _ (by omega) (by omega)) (hnext _ _ _ _ (by omega) (by omega))
          change tapeOf (base k) midCtl x (y + 1) (-1) = 1
          rw [tapeOf_left hb (by omega), if_pos (by omega)]

/-- With no flag set, dispatching does nothing. -/
theorem home_dispatch_none (k : Nat) (a : (Int → Nat) × List Nat × List Nat) :
    ∀ (m : Minsky.Program) (i : Nat),
    (∀ n, i ≤ n → n < i + m.length → a.1 (2 + n) = 0) → Home cells (dispatch k i m) a a
  | [], _, _ => .nil _
  | instr :: rest, i, h => by
      rw [List.length_cons] at h
      exact home_append (home_while_zero (h i (by omega) (by omega)))
        (home_dispatch_none k a rest (i + 1) fun n hn hn' => h n (by omega) (by omega))

/-- With one flag set, dispatching runs that instruction and no other. -/
theorem home_dispatch (hc : cells.HoldsBit) (k : Nat) {instr : Minsky.Instruction}
    {T : Int → Nat} {i o : List Nat} {r : (Int → Nat) × List Nat × List Nat} (pc : Nat)
    (hpc : T (2 + pc) = 1)
    (hbody : Home cells (instrBlock k instr) (update T (2 + pc) 0, i, o) r) :
    ∀ (m : Minsky.Program) (j : Nat), j ≤ pc → m[pc - j]? = some instr →
    (∀ n : Nat, n ≠ pc → n < j + m.length → T (2 + n) = 0) →
    (∀ n : Nat, n < j + m.length → r.1 (2 + n) = 0) → Home cells (dispatch k j m) (T, i, o) r
  | [], _, _, hget, _, _ => by cases hget
  | ins :: rest, j, hj, hget, hT, hr => by
      rw [List.length_cons] at hT hr
      by_cases h : j = pc
      · subst h
        rw [Nat.sub_self, List.getElem?_cons_zero] at hget
        cases hget
        refine home_append (home_while_once ?_ (home_append (home_clear hc hpc i o) hbody)
          (hr j (by omega))) (home_dispatch_none k r rest (j + 1) fun n hn hn' => hr n (by omega))
        change T (2 + j) ≠ 0
        rw [hpc]
        exact Nat.one_ne_zero
      · rw [show pc - j = pc - (j + 1) + 1 by omega, List.getElem?_cons_succ] at hget
        exact home_append (home_while_zero (hT j h (by omega)))
          (home_dispatch hc k pc hpc hbody rest (j + 1) (by omega) hget
            (fun n hn hn' => hT n hn (by omega)) (fun n hn => hr n (by omega)))

/-- With no next flag set, no flag moves. -/
theorem home_advanceFlags_none (k : Nat) (a : (Int → Nat) × List Nat × List Nat) :
    ∀ N : Nat, (∀ n : Nat, n < N → a.1 (2 + k + n) = 0) → Home cells (advanceFlags k N) a a
  | 0, _ => .nil _
  | N + 1, h => home_append (home_advanceFlags_none k a N fun n hn => h n (by omega))
      (home_while_zero (h N (by omega)))

/-- The flag for the next instruction becomes the flag for the current one. -/
theorem home_advanceFlags (hc : cells.HoldsBit) (k pc : Nat) {T : Int → Nat} (i o : List Nat)
    (hpck : pc < k) (hpc : T (2 + k + pc) = 1) (h0 : T (2 + pc) = 0) :
    ∀ N : Nat, pc < N → N ≤ k → (∀ n : Nat, n ≠ pc → n < N → T (2 + k + n) = 0) →
      Home cells (advanceFlags k N) (T, i, o)
        (update (update T (2 + k + pc) 0) (2 + pc) 1, i, o)
  | 0, h, _, _ => by omega
  | N + 1, hN, hk, h => by
      have hother : ∀ n : Nat, n ≠ pc → n < N + 1 →
          update (update T (2 + k + pc) 0) (2 + pc) 1 (2 + k + n) = 0 := by
        intro n hn hn'
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h n hn hn']
      by_cases hp : pc = N
      · subst hp
        refine home_append (home_advanceFlags_none k (T, i, o) pc
          fun n hn => h n (by omega) (by omega)) (home_while_once ?_
            (home_append (home_clear hc hpc i o) (home_set hc ?_ i o)) ?_)
        · change T (2 + k + pc) ≠ 0
          rw [hpc]
          exact Nat.one_ne_zero
        · rw [Function.update_of_ne (by omega), h0]
        · change update (update T (2 + k + pc) 0) (2 + pc) 1 (2 + k + pc) = 0
          rw [Function.update_of_ne (by omega), Function.update_self]
      · exact home_append (home_advanceFlags hc k pc i o hpck hpc h0 N (by omega) (by omega)
          fun n hn hn' => h n hn (by omega)) (home_while_zero (hother N (Ne.symm hp) (by omega)))

/-- The tape at the top of the loop, for a machine with `k` instructions. -/
def loopTape (k : Nat) (s : Minsky.State) : Int → Nat :=
  tapeOf (base k) (pcCtl k s.pc) s.c1 s.c2

/-- The tape once the machine has stopped: the counters and nothing else. -/
def stopTape (k : Nat) (s : Minsky.State) : Int → Nat :=
  tapeOf (base k) (fun _ => 0) s.c1 s.c2

/-- Once stopped, every control cell is zero. -/
theorem stopTape_control (k : Nat) (s : Minsky.State) {j : Int} (h0 : 0 ≤ j)
    (hb : j ≤ base k) : stopTape k s j = 0 :=
  tapeOf_control h0 hb

/-- A machine step is the effect of the instruction it is at. -/
theorem step_eq_stepInstr {m : Minsky.Program} {s : Minsky.State} {instr : Minsky.Instruction}
    (hget : (m : List Minsky.Instruction)[s.pc]? = some instr) (hne : instr ≠ .halt) :
    Minsky.step m s = some (Minsky.stepInstr instr s) := by
  unfold Minsky.step
  rw [hget]
  cases instr with
  | halt => exact absurd rfl hne
  | inc1 n => rfl
  | inc2 n => rfl
  | jzdec1 z n => exact (apply_ite some _ _ _).symm
  | jzdec2 z n => exact (apply_ite some _ _ _).symm

section Pass

variable (hc : cells.HoldsBit) (m : Minsky.Program) (s : Minsky.State)
  {instr : Minsky.Instruction} (hget : (m : List Minsky.Instruction)[s.pc]? = some instr)
  (i o : List Nat)

include hget in
/-- What a pass over the loop starts with: the current flag set, no other, and
    `midCtl` once it is cleared. -/
theorem loopTape_flags : s.pc < m.length ∧ loopTape m.length s (2 + s.pc) = 1 ∧
    (∀ n : Nat, n ≠ s.pc → n < m.length → loopTape m.length s (2 + n) = 0) ∧
    update (loopTape m.length s) (2 + s.pc) 0 = tapeOf (base m.length) midCtl s.c1 s.c2 := by
  have hlt : s.pc < m.length := (List.getElem?_eq_some_iff.mp hget).1
  unfold loopTape base
  refine ⟨hlt, ?_, fun n hn hn' => ?_, ?_⟩
  · rw [tapeOf_control (by omega) (by omega)]
    exact if_pos ⟨hlt, Or.inr rfl⟩
  · rw [tapeOf_control (by omega) (by omega)]
    exact if_neg (by omega)
  · rw [update_tapeOf (by omega) (by omega)]
    refine congrArg (fun ctl => tapeOf _ ctl s.c1 s.c2) (funext fun j => ?_)
    unfold pcCtl midCtl
    rw [Function.update_apply]
    split_ifs <;> first | rfl | omega

include hc hget in
/-- One pass over the loop is one step of the machine. -/
theorem home_pass (hne : instr ≠ .halt) :
    Home cells (dispatch m.length 0 m ++ advanceFlags m.length m.length)
      (loopTape m.length s, i, o) (loopTape m.length (Minsky.stepInstr instr s), i, o) := by
  rcases loopTape_flags m s hget with ⟨hlt, hflag, hothers, hclear⟩
  have hblock := home_instrBlock hc m.length instr hne s i o
  rw [← hclear] at hblock
  generalize Minsky.stepInstr instr s = s' at hblock ⊢
  -- After the instruction, only the next flag is set.
  have hnext : ∀ n : Nat, n < m.length →
      tapeOf (base m.length) (nextCtl m.length s'.pc) s'.c1 s'.c2 (2 + n) = 0 := by
    intro n hn
    rw [tapeOf_control (by omega) (by unfold base; omega)]
    exact if_neg (by omega)
  refine home_append (home_dispatch hc m.length s.pc hflag hblock m 0 (Nat.zero_le _) hget
    (fun n hn hn' => hothers n hn (by omega)) (fun n hn => hnext n (by omega))) ?_
  by_cases hs : s'.pc < m.length
  · have hadv := home_advanceFlags hc m.length s'.pc
      (T := tapeOf (base m.length) (nextCtl m.length s'.pc) s'.c1 s'.c2) i o hs ?_
      (hnext _ hs) m.length hs (Nat.le_refl _) ?_
    · rw [update_tapeOf (by omega) (by unfold base; omega),
        update_tapeOf (by omega) (by unfold base; omega)] at hadv
      have hctl : update (update (nextCtl m.length s'.pc) (2 + m.length + s'.pc) 0)
          (2 + s'.pc) 1 = pcCtl m.length s'.pc := by
        funext j
        unfold nextCtl pcCtl
        rw [Function.update_apply, Function.update_apply]
        split_ifs <;> first | rfl | omega
      rwa [hctl] at hadv
    · rw [tapeOf_control (by omega) (by unfold base; omega)]
      exact if_pos ⟨hs, Or.inr rfl⟩
    · intro n hn hn'
      rw [tapeOf_control (by omega) (by unfold base; omega)]
      exact if_neg (by omega)
  · -- There is no such instruction, so nothing is flagged and the loop will stop.
    have hctl : nextCtl m.length s'.pc = pcCtl m.length s'.pc := by
      funext j
      exact (if_neg fun h => hs h.1).trans (if_neg fun h => hs h.1).symm
    unfold loopTape
    rw [← hctl]
    refine home_advanceFlags_none m.length _ m.length fun n hn => ?_
    change tapeOf _ _ _ _ _ = 0
    rw [tapeOf_control (by omega) (by unfold base; omega)]
    exact if_neg fun h => hs h.1

include hc hget in
/-- A pass on `halt` clears the control cells, which stops the loop. -/
theorem home_pass_halt (hh : instr = .halt) :
    Home cells (dispatch m.length 0 m ++ advanceFlags m.length m.length)
      (loopTape m.length s, i, o) (stopTape m.length s, i, o) := by
  subst hh
  rcases loopTape_flags m s hget with ⟨hlt, hflag, hothers, hclear⟩
  have hblock := home_clear hc (z := 1) (T := tapeOf (base m.length) midCtl s.c1 s.c2) ?_ i o
  · rw [update_tapeOf (by omega) (by unfold base; omega)] at hblock
    have hctl : update midCtl 1 0 = fun _ => 0 := by
      funext j
      unfold midCtl
      rw [Function.update_apply]
      split_ifs <;> rfl
    rw [hctl, ← hclear] at hblock
    exact home_append (home_dispatch (instr := .halt) hc m.length s.pc hflag hblock m 0
      (Nat.zero_le _) hget (fun n hn hn' => hothers n hn (by omega))
      (fun n hn => stopTape_control _ s (by omega) (by unfold base; omega)))
      (home_advanceFlags_none m.length _ m.length
        fun n hn => stopTape_control _ s (by omega) (by unfold base; omega))
  · rw [tapeOf_control (by omega) (by unfold base; omega)]
    rfl

end Pass

/-- The loop starts exactly when the machine has an instruction to run. -/
theorem loopTape_running (k : Nat) (s : Minsky.State) :
    loopTape k s 1 = if s.pc < k then 1 else 0 := by
  unfold loopTape
  rw [tapeOf_control (by omega) (by unfold base; omega)]
  exact if_congr (and_iff_left (Or.inl rfl)) rfl rfl

/-- If the machine halts, so does the loop, leaving the machine's counters. -/
theorem home_loop (hc : cells.HoldsBit) (m : Minsky.Program) {s u : Minsky.State}
    (h : Minsky.RunsTo m s u) (i o : List Nat) :
    Home cells (whileCell 1 (dispatch m.length 0 m ++ advanceFlags m.length m.length))
      (loopTape m.length s, i, o) (stopTape m.length u, i, o) := by
  have hrun : ∀ {s : Minsky.State} {instr : Minsky.Instruction},
      (m : List Minsky.Instruction)[s.pc]? = some instr → loopTape m.length s 1 ≠ 0 := by
    intro s instr hget
    rw [loopTape_running, if_pos (List.getElem?_eq_some_iff.mp hget).1]
    exact Nat.one_ne_zero
  induction h with
  | halt s hs =>
      rcases hs with hget | hget
      · exact home_while_once (hrun hget) (home_pass_halt hc m s hget i o rfl)
          (stopTape_control _ s (by omega) (by unfold base; omega))
      · have hge : ¬s.pc < m.length := Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp hget)
        have htape : loopTape m.length s = stopTape m.length s :=
          congrArg (fun ctl => tapeOf _ ctl s.c1 s.c2) (funext fun _ => if_neg fun h => hge h.1)
        rw [htape]
        exact home_while_zero (stopTape_control _ s (by omega) (by unfold base; omega))
  | step s s' u hstep _ ih =>
      cases hget : (m : List Minsky.Instruction)[s.pc]? with
      | none => unfold Minsky.step at hstep; rw [hget] at hstep; cases hstep
      | some instr =>
          have hne : instr ≠ .halt := by
            rintro rfl
            unfold Minsky.step at hstep
            rw [hget] at hstep
            cases hstep
          rw [step_eq_stepInstr hget hne] at hstep
          cases hstep
          exact home_while_step (hrun hget) (home_pass hc m s hget i o hne) ih

/-- If the loop halts, so does the machine. Each pass that the loop made was
    one step, so the machine's run is read off the loop's. -/
theorem runsTo_of_loop (hc : cells.HoldsBit) (m : Minsky.Program) {s : Minsky.State}
    {i o : List Nat} {t : State}
    (h : BigStep cells (whileCell 1 (dispatch m.length 0 m ++ advanceFlags m.length m.length))
      ⟨0, loopTape m.length s, i, o⟩ t) : ∃ u, Minsky.RunsTo m s u := by
  rcases bigStep_append_inv h _ _ rfl with ⟨v, hv, -⟩
  rcases bigStep_append_inv hv _ _ rfl with ⟨w, hw, hloop⟩
  cases bigStep_deterministic hw (bigStep_movePtr cells 0 1 _ _ _)
  -- Induct on the loop's own run, which the induction must see as a loop.
  generalize hprog : [Instruction.loop (movePtr 1 0 ++
    (dispatch m.length 0 m ++ advanceFlags m.length m.length) ++ movePtr 0 1)] = prog at hloop
  generalize hst : (⟨1, loopTape m.length s, i, o⟩ : State) = st at hloop
  clear h hv hw
  induction hloop generalizing s with
  | nil => cases hprog
  | cmd heff => cases hprog; cases heff
  | skip h0 =>
      cases hprog
      subst hst
      change loopTape m.length s 1 = 0 at h0
      rw [loopTape_running] at h0
      have hge : ¬s.pc < m.length := fun hlt => by rw [if_pos hlt] at h0; cases h0
      exact ⟨s, .halt s (Or.inr (List.getElem?_eq_none_iff.mpr (Nat.not_lt.mp hge)))⟩
  | again h0 hbody _ _ ih =>
      cases hprog
      subst hst
      change loopTape m.length s 1 ≠ 0 at h0
      cases hget : (m : List Minsky.Instruction)[s.pc]? with
      | none => exact ⟨s, .halt s (Or.inr hget)⟩
      | some instr =>
          by_cases hh : instr = .halt
          · exact ⟨s, .halt s (Or.inl (hh ▸ hget))⟩
          · have hpass := bigStep_append (bigStep_append (bigStep_movePtr cells 1 0 _ _ _)
              (home_pass hc m s hget i o hh)) (bigStep_movePtr cells 0 1 _ _ _)
            cases bigStep_deterministic hbody hpass
            rcases ih rfl rfl with ⟨u, hu⟩
            exact ⟨u, .step _ _ _ (step_eq_stepInstr hget hh) hu⟩

/-- Setting the machine running, from its counters alone. -/
theorem home_start (hc : cells.HoldsBit) (m : Minsky.Program) (x y : Nat) (i o : List Nat) :
    Home cells (start m) (stopTape m.length ⟨0, x, y⟩, i, o)
      (loopTape m.length ⟨0, x, y⟩, i, o) := by
  unfold start loopTape stopTape
  by_cases hm : m = []
  · rw [if_pos hm, hm]
    have hctl : pcCtl ([] : Minsky.Program).length 0 = fun _ => 0 :=
      funext fun _ => if_neg fun h => absurd h.1 (Nat.lt_irrefl 0)
    rw [hctl]
    exact .nil _
  · rw [if_neg hm]
    have hpos : 0 < m.length := List.length_pos_iff.mpr hm
    have h₁ := home_set hc (z := 1) (T := tapeOf (base m.length) (fun _ => 0) x y)
      (tapeOf_control (by omega) (by unfold base; omega)) i o
    rw [update_tapeOf (by omega) (by unfold base; omega)] at h₁
    have h₂ := home_set hc (z := 2) (T := tapeOf (base m.length) (update (fun _ => 0) 1 1) x y)
      ?_ i o
    · rw [update_tapeOf (by omega) (by unfold base; omega)] at h₂
      have hctl : update (update (fun _ => 0) (1 : Int) 1) 2 1 = pcCtl m.length 0 := by
        funext j
        unfold pcCtl
        rw [Function.update_apply, Function.update_apply]
        split_ifs <;> first | rfl | omega
      rw [hctl] at h₂
      exact home_append h₁ h₂
    · rw [tapeOf_control (by omega) (by unfold base; omega)]
      rfl

end Unary

end LeanBF
