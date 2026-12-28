/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.SmallCompiler
import LeanBF.Theory.Cells
import LeanBF.Theory.Completeness
import LeanBF.Theory.Displacement
import LeanBF.Theory.Unary.Constant
import LeanBF.Theory.Unary.Machine

/-!
# The Five-Cell Compiler Is Correct

`Small.compile` follows the machine both ways: if the machine halts, so does
the program, with the machine's counters on its tape (`small_runs`), and if the
program halts, so does the machine (`small_halts_iff`). It stays in cells `0`
to `4` (`frame_compile`) and writes nothing.

## Main definitions

* `five`: The five cells, on an otherwise blank tape.
* `after`: The five cells after one instruction.
* `running`: The five cells while the machine runs.
* `stopped`: The five cells once it has stopped.

## Theorems

* `five_cell`: Reading a cell.
* `five_zero`: A cell that holds `0`.
* `five_ne`: A cell that does not.
* `five_incs`: Adding a constant to a cell.
* `five_decs`: Subtracting a constant from a cell.
* `home_decrement1`: The conditional on the first counter.
* `home_decrement2`: The conditional on the second counter.
* `home_execute`: What an instruction does.
* `after_zero`: It leaves cells `0` and `1` at zero.
* `home_dispatch`: Finding the instruction and running it.
* `home_pass`: One pass, given what the instruction leaves.
* `home_pass_step`: One pass is one step.
* `home_pass_stop`: The last pass stops the loop.
* `running_ne`: Cell `0` is not zero while the machine is running.
* `home_run`: The loop follows the machine.
* `runsTo_of_run`: If the loop halts, so does the machine.
* `five_simState`: The five cells at the start.
* `small_runs`: The program ends with the machine's counters.
* `small_halts_iff`: The program halts exactly when the machine does.
* `disp_replicate_dec_val`: Repeating `-` does not move the pointer.
* `frame_atCell`: Going to a cell and back.
* `frame_whileCell`: A loop on a cell.
* `frame_incsAt`: Adding a constant.
* `frame_decsAt`: Subtracting a constant.
* `frame_decrement`: The conditional stays in five cells.
* `frame_dispatch`: So does the dispatch.
* `frame_compile`: So does the whole program.
-/

namespace LeanBF

namespace Small

open Unary (Home home_append home_while_zero home_while_step home_while_once home_countLoop
  home_incs home_decs incsAt decsAt whileCell atCell)

/-- The five cells holding `l`, on an otherwise blank tape. -/
def five (l : List Nat) : Int → Nat := row (fun _ => 0) 0 l

/-- Reading a cell. -/
theorem five_cell (l : List Nat) (n : Nat) : five l n = l.getD n 0 := by
  have h := row_apply (fun _ => 0) 0 l n
  rwa [Int.zero_add] at h

/-- A cell that holds `0`. -/
theorem five_zero (n : Nat) {l i o : List Nat} (h : l.getD n 0 = 0) :
    ((five l, i, o) : (Int → Nat) × List Nat × List Nat).1 n = 0 :=
  (five_cell l n).trans h

/-- A cell that does not. -/
theorem five_ne (n : Nat) {l i o : List Nat} {k : Nat} (h : l.getD n 0 = k + 1) :
    ((five l, i, o) : (Int → Nat) × List Nat × List Nat).1 n ≠ 0 :=
  fun h0 => Nat.succ_ne_zero k (h.symm.trans ((five_cell l n).symm.trans h0))

section Blocks

variable {l : List Nat} (i o : List Nat)

/-- Adding a constant to a cell. -/
theorem five_incs {n k : Nat} (v : Nat) (hn : n < l.length) (hv : l.getD n 0 + k = v) :
    Home .unbounded (incsAt n k) (five l, i, o) (five (l.set n v), i, o) := by
  have h := home_incs (exactTo_unbounded v) n (five l) i o k (by rw [five_cell, hv])
  have hset := update_row (fun _ => 0) 0 l hn v
  rw [Int.zero_add] at hset
  rw [five_cell, hv] at h
  unfold five at h ⊢
  rwa [hset] at h

/-- Subtracting a constant from a cell. -/
theorem five_decs {n k : Nat} (v : Nat) (hn : n < l.length) (hv : l.getD n 0 = v + k) :
    Home .unbounded (decsAt n k) (five l, i, o) (five (l.set n v), i, o) := by
  have h := home_decs (exactTo_unbounded (v + k)) n (five l) i o k v
    ((five_cell l n).trans hv) (Nat.le_refl _)
  have hset := update_row (fun _ => 0) 0 l hn v
  rw [Int.zero_add] at hset
  unfold five at h ⊢
  rwa [hset] at h

/-- The five cells after an instruction, from counters `x` and `y`. -/
def after (instr : Option Minsky.Instruction) (x y : Nat) : List Nat :=
  match instr with
  | none => [0, 0, x, y, 0]
  | some .halt => [0, 0, x, y, 0]
  | some instr =>
    [0, 0, (Minsky.stepInstr instr ⟨0, x, y⟩).c1, (Minsky.stepInstr instr ⟨0, x, y⟩).c2,
      (Minsky.stepInstr instr ⟨0, x, y⟩).pc + 1]

/-- Subtracting one from the first counter, or jumping if it is zero. -/
theorem home_decrement1 (z n x y : Nat) :
    Home .unbounded (decrement 2 z n) (five [0, 0, x, y, 0], i, o)
      (five (after (some (.jzdec1 z n)) x y), i, o) := by
  refine home_append (five_incs (l := [0, 0, x, y, 0]) (n := 4) i o (z + 1)
    (Nat.lt_succ_self 4) (Nat.zero_add _)) ?_
  cases x with
  | zero =>
      exact home_append (home_while_zero (five_zero 2 rfl)) (home_while_zero (five_zero 1 rfl))
  | succ x =>
      have hout := home_countLoop (cells := .unbounded) (z := 2)
        (body := decsAt 2 1 ++ incsAt 1 1)
        (fun m => (five [0, x - m, m, y, n + 1], i, o)) (five_zero 2 rfl) x fun m hm =>
          ⟨five_ne 2 rfl,
            home_append (five_decs (l := [0, x - (m + 1), m + 1, y, n + 1]) (n := 2) i o m
              (Nat.lt_of_sub_eq_succ rfl) rfl)
            (five_incs (l := [0, x - (m + 1), m, y, n + 1]) (n := 1) i o (x - m)
              (Nat.lt_of_sub_eq_succ rfl) (show x - (m + 1) + 1 = x - m by omega))⟩
      have hback := home_countLoop (cells := .unbounded) (z := 1)
        (body := decsAt 1 1 ++ incsAt 2 1)
        (fun m => (five [0, m, x - m, y, n + 1], i, o)) (five_zero 1 rfl) x fun m hm =>
          ⟨five_ne 1 rfl,
            home_append (five_decs (l := [0, m + 1, x - (m + 1), y, n + 1]) (n := 1) i o m
              (Nat.lt_of_sub_eq_succ rfl) rfl)
            (five_incs (l := [0, m, x - (m + 1), y, n + 1]) (n := 2) i o (x - m)
              (Nat.lt_of_sub_eq_succ rfl) (show x - (m + 1) + 1 = x - m by omega))⟩
      change Home _ _ (five [0, x - x, x, y, n + 1], i, o) (five [0, x, 0, y, n + 1], i, o) at hout
      change Home _ _ (five [0, x, x - x, y, n + 1], i, o) (five [0, 0, x, y, n + 1], i, o) at hback
      rw [Nat.sub_self] at hout hback
      refine home_append (home_while_once (five_ne 2 rfl) (home_append
          (five_decs (l := [0, 0, x + 1, y, z + 1]) (n := 2) i o x
            (Nat.lt_of_sub_eq_succ rfl) rfl) (home_append
          (five_decs (l := [0, 0, x, y, z + 1]) (n := 4) (k := z + 1) i o 0
            (Nat.lt_succ_self 4) (Nat.zero_add _).symm) (home_append
          (five_incs (l := [0, 0, x, y, 0]) (n := 4) i o (n + 1)
            (Nat.lt_succ_self 4) (Nat.zero_add _)) hout))) (five_zero 2 rfl)) hback

/-- Subtracting one from the second counter, or jumping if it is zero. -/
theorem home_decrement2 (z n x y : Nat) :
    Home .unbounded (decrement 3 z n) (five [0, 0, x, y, 0], i, o)
      (five (after (some (.jzdec2 z n)) x y), i, o) := by
  refine home_append (five_incs (l := [0, 0, x, y, 0]) (n := 4) i o (z + 1)
    (Nat.lt_succ_self 4) (Nat.zero_add _)) ?_
  cases y with
  | zero =>
      exact home_append (home_while_zero (five_zero 3 rfl)) (home_while_zero (five_zero 1 rfl))
  | succ y =>
      have hout := home_countLoop (cells := .unbounded) (z := 3)
        (body := decsAt 3 1 ++ incsAt 1 1)
        (fun m => (five [0, y - m, x, m, n + 1], i, o)) (five_zero 3 rfl) y fun m hm =>
          ⟨five_ne 3 rfl,
            home_append (five_decs (l := [0, y - (m + 1), x, m + 1, n + 1]) (n := 3) i o m
              (Nat.lt_of_sub_eq_succ rfl) rfl)
            (five_incs (l := [0, y - (m + 1), x, m, n + 1]) (n := 1) i o (y - m)
              (Nat.lt_of_sub_eq_succ rfl) (show y - (m + 1) + 1 = y - m by omega))⟩
      have hback := home_countLoop (cells := .unbounded) (z := 1)
        (body := decsAt 1 1 ++ incsAt 3 1)
        (fun m => (five [0, m, x, y - m, n + 1], i, o)) (five_zero 1 rfl) y fun m hm =>
          ⟨five_ne 1 rfl,
            home_append (five_decs (l := [0, m + 1, x, y - (m + 1), n + 1]) (n := 1) i o m
              (Nat.lt_of_sub_eq_succ rfl) rfl)
            (five_incs (l := [0, m, x, y - (m + 1), n + 1]) (n := 3) i o (y - m)
              (Nat.lt_of_sub_eq_succ rfl) (show y - (m + 1) + 1 = y - m by omega))⟩
      change Home _ _ (five [0, y - y, x, y, n + 1], i, o) (five [0, y, x, 0, n + 1], i, o) at hout
      change Home _ _ (five [0, y, x, y - y, n + 1], i, o) (five [0, 0, x, y, n + 1], i, o) at hback
      rw [Nat.sub_self] at hout hback
      refine home_append (home_while_once (five_ne 3 rfl) (home_append
          (five_decs (l := [0, 0, x, y + 1, z + 1]) (n := 3) i o y
            (Nat.lt_of_sub_eq_succ rfl) rfl) (home_append
          (five_decs (l := [0, 0, x, y, z + 1]) (n := 4) (k := z + 1) i o 0
            (Nat.lt_succ_self 4) (Nat.zero_add _).symm) (home_append
          (five_incs (l := [0, 0, x, y, 0]) (n := 4) i o (n + 1)
            (Nat.lt_succ_self 4) (Nat.zero_add _)) hout))) (five_zero 3 rfl)) hback

/-- What an instruction does. -/
theorem home_execute (instr : Minsky.Instruction) (x y : Nat) :
    Home .unbounded (execute instr) (five [0, 0, x, y, 0], i, o)
      (five (after (some instr) x y), i, o) :=
  match instr with
  | .inc1 n => home_append
      (five_incs (l := [0, 0, x, y, 0]) (n := 2) i o (x + 1) (Nat.lt_of_sub_eq_succ rfl) rfl)
      (five_incs (l := [0, 0, x + 1, y, 0]) (n := 4) i o (n + 1) (Nat.lt_succ_self 4)
        (Nat.zero_add _))
  | .inc2 n => home_append
      (five_incs (l := [0, 0, x, y, 0]) (n := 3) i o (y + 1) (Nat.lt_of_sub_eq_succ rfl) rfl)
      (five_incs (l := [0, 0, x, y + 1, 0]) (n := 4) i o (n + 1) (Nat.lt_succ_self 4)
        (Nat.zero_add _))
  | .jzdec1 z n => home_decrement1 i o z n x y
  | .jzdec2 z n => home_decrement2 i o z n x y
  | .halt => .nil _

/-- Cells `0` and `1` are zero after any instruction. -/
theorem after_zero (instr : Option Minsky.Instruction) (x y : Nat) :
    five (after instr x y) 0 = 0 ∧ five (after instr x y) 1 = 0 := by
  match instr with
  | none | some .halt | some (.inc1 _) | some (.inc2 _) | some (.jzdec1 _ _)
  | some (.jzdec2 _ _) => exact ⟨five_cell _ 0, five_cell _ 1⟩

/-- Cell `0` counts down to its instruction, which runs. -/
theorem home_dispatch (x y : Nat) : ∀ (m : Minsky.Program) (pc : Nat),
    Home .unbounded (dispatch m) (five [pc, 0, x, y, 0], i, o)
      (five (after (m : List Minsky.Instruction)[pc]? x y), i, o)
  | [], pc => home_countLoop (cells := .unbounded) (z := 0) (body := decsAt 0 1)
      (fun m => (five [m, 0, x, y, 0], i, o)) (five_zero 0 rfl) pc fun m _ =>
        ⟨five_ne 0 rfl,
          five_decs (l := [m + 1, 0, x, y, 0]) (n := 0) i o m (Nat.succ_pos 4) rfl⟩
  | instr :: _, 0 =>
      home_append (five_incs (l := [0, 0, x, y, 0]) (n := 1) i o 1
        (Nat.lt_of_sub_eq_succ rfl) rfl) <|
      home_append (home_while_zero (five_zero 0 rfl)) <|
      home_while_once (five_ne 1 rfl)
        (home_append (five_decs (l := [0, 1, x, y, 0]) (n := 1) i o 0
          (Nat.lt_of_sub_eq_succ rfl) rfl) (home_execute i o instr x y))
        (after_zero (some instr) x y).2
  | _ :: rest, pc + 1 =>
      home_append (five_incs (l := [pc + 1, 0, x, y, 0]) (n := 1) i o 1
        (Nat.lt_of_sub_eq_succ rfl) rfl) <|
      home_append (home_while_once
        (b := (five (after (rest : List Minsky.Instruction)[pc]? x y), i, o))
        (five_ne 0 rfl)
        (home_append (five_decs (l := [pc + 1, 1, x, y, 0]) (n := 0) i o pc
          (Nat.succ_pos 4) rfl) <|
          home_append (five_decs (l := [pc, 1, x, y, 0]) (n := 1) i o 0
            (Nat.lt_of_sub_eq_succ rfl) rfl) (home_dispatch x y rest pc))
        (after_zero _ x y).1) (home_while_zero (after_zero _ x y).2)

/-- One pass from program counter `pc`, given what the instruction leaves. -/
theorem home_pass (m : Minsky.Program) (pc x y x' y' k : Nat)
    (h : after (m : List Minsky.Instruction)[pc]? x y = [0, 0, x', y', k]) :
    Home .unbounded (pass m) (five [pc + 1, 0, x, y, 0], i, o) (five [k, 0, x', y', 0], i, o) := by
  have hrun := home_dispatch i o x y m pc
  rw [h] at hrun
  have hmove := home_countLoop (cells := .unbounded) (z := 4) (body := decsAt 4 1 ++ incsAt 0 1)
    (fun m => (five [k - m, 0, x', y', m], i, o)) (five_zero 4 rfl) k fun m hm =>
      ⟨five_ne 4 rfl,
        home_append (five_decs (l := [k - (m + 1), 0, x', y', m + 1]) (n := 4) i o m
          (Nat.lt_succ_self 4) rfl)
        (five_incs (l := [k - (m + 1), 0, x', y', m]) (n := 0) i o (k - m) (Nat.succ_pos 4)
          (show k - (m + 1) + 1 = k - m by omega))⟩
  change Home _ _ (five [k - k, 0, x', y', k], i, o) _ at hmove
  rw [Nat.sub_self] at hmove
  exact home_append (five_decs (l := [pc + 1, 0, x, y, 0]) (n := 0) i o pc
    (Nat.succ_pos 4) rfl) (home_append hrun hmove)

end Blocks

/-- The five cells while the machine is in state `s`. -/
def running (s : Minsky.State) : Int → Nat := five [s.pc + 1, 0, s.c1, s.c2, 0]

/-- The five cells once the machine has stopped in state `s`. -/
def stopped (s : Minsky.State) : Int → Nat := five [0, 0, s.c1, s.c2, 0]

section Machine

variable (m : Minsky.Program) {s u : Minsky.State} (i o : List Nat)

/-- One pass is one step. -/
theorem home_pass_step {s' : Minsky.State} (h : Minsky.step m s = some s') :
    Home .unbounded (pass m) (running s, i, o) (running s', i, o) := by
  refine home_pass i o m s.pc s.c1 s.c2 s'.c1 s'.c2 (s'.pc + 1) ?_
  cases hget : (m : List Minsky.Instruction)[s.pc]? with
  | none => unfold Minsky.step at h; rw [hget] at h; cases h
  | some instr =>
      have hne : instr ≠ .halt := by rintro rfl; unfold Minsky.step at h; rw [hget] at h; cases h
      rw [Unary.step_eq_stepInstr hget hne] at h
      cases h
      rcases s with ⟨pc, x, y⟩
      cases instr with
      | halt => exact absurd rfl hne
      | inc1 _ | inc2 _ => rfl
      | jzdec1 _ _ => cases x <;> rfl
      | jzdec2 _ _ => cases y <;> rfl

/-- The last pass stops the loop. -/
theorem home_pass_stop (h : (m : List Minsky.Instruction)[s.pc]? = some .halt ∨
      (m : List Minsky.Instruction)[s.pc]? = none) :
    Home .unbounded (pass m) (running s, i, o) (stopped s, i, o) :=
  home_pass i o m s.pc s.c1 s.c2 s.c1 s.c2 0 (by rcases h with h | h <;> rw [h] <;> rfl)

/-- Cell `0` is not zero while the machine is running. -/
theorem running_ne (s : Minsky.State) : running s 0 ≠ 0 :=
  five_ne (l := [s.pc + 1, 0, s.c1, s.c2, 0]) (i := []) (o := []) 0 rfl

/-- If the machine halts, so does the program, with the machine's counters. -/
theorem home_run (h : Minsky.RunsTo m s u) :
    Home .unbounded (compile m) (running s, i, o) (stopped u, i, o) := by
  induction h with
  | halt s hs => exact home_while_once (running_ne s) (home_pass_stop m i o hs) (five_zero 0 rfl)
  | step s s' u hstep _ ih => exact home_while_step (running_ne s) (home_pass_step m i o hstep) ih

/-- If the program halts, so does the machine: each pass was one step. -/
theorem runsTo_of_run {t : State}
    (h : BigStep .unbounded (compile m) ⟨0, running s, i, o⟩ t) : ∃ u, Minsky.RunsTo m s u := by
  rcases bigStep_append_inv h _ _ rfl with ⟨v, hv, -⟩
  rcases bigStep_append_inv hv _ _ rfl with ⟨w, hw, hloop⟩
  cases bigStep_deterministic hw (bigStep_movePtr .unbounded 0 0 _ _ _)
  generalize hprog : [Instruction.loop (Compiler.movePtr 0 0 ++ pass m ++
    Compiler.movePtr 0 0)] = prog at hloop
  generalize hst : (⟨0, running s, i, o⟩ : State) = st at hloop
  clear h hv hw
  induction hloop generalizing s with
  | nil => cases hprog
  | cmd heff => cases hprog; cases heff
  | skip h0 =>
      subst hst
      exact absurd h0 (running_ne s)
  | again h0 hbody _ _ ih =>
      cases hprog
      subst hst
      cases hstep : Minsky.step m s with
      | none =>
          refine ⟨s, .halt s ?_⟩
          cases hget : (m : List Minsky.Instruction)[s.pc]? with
          | none => exact .inr rfl
          | some instr =>
              refine .inl (Classical.byContradiction fun hne => ?_)
              rw [Unary.step_eq_stepInstr hget fun h => hne (congrArg some h)] at hstep
              cases hstep
      | some s' =>
          have hpass := bigStep_append (bigStep_append (bigStep_movePtr .unbounded 0 0 _ _ _)
            (home_pass_step m i o hstep)) (bigStep_movePtr .unbounded 0 0 _ _ _)
          cases bigStep_deterministic hbody hpass
          rcases ih rfl rfl with ⟨u, hu⟩
          exact ⟨u, .step _ _ _ hstep hu⟩

end Machine

/-- The five cells at the start are the tape that `Core.Compiler`'s programs
    also start from. -/
theorem five_simState (x y : Nat) :
    (⟨0, running ⟨0, x, y⟩, [], []⟩ : State) = simState ⟨0, x, y⟩ := by
  refine State.ext rfl (funext fun j => ?_) rfl rfl
  change row (fun _ => 0) 0 [1, 0, x, y, 0] j = if j = 0 then 1 else if j = 1 then 0 else
    if j = 2 then x else if j = 3 then y else 0
  by_cases hneg : j < 0
  · unfold row
    rw [if_pos hneg, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rcases Int.eq_ofNat_of_zero_le (Int.not_lt.mp hneg) with ⟨n, rfl⟩
    have h := row_apply (fun _ => 0) 0 [1, 0, x, y, 0] n
    rw [Int.zero_add] at h
    rw [h]
    match n with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | n + 5 =>
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rfl

/-- If the machine halts, the program ends with the machine's counters on its
    tape and nothing written. -/
theorem small_runs (m : Minsky.Program) {x y : Nat} {u : Minsky.State}
    (h : Minsky.RunsTo m ⟨0, x, y⟩ u) :
    ∃ t, RunsTo (compile m, simState ⟨0, x, y⟩) t ∧
      HaltsWith { pc := 0, c1 := u.c1, c2 := u.c2 } t ∧ t.output = [] := by
  have hrun := home_run m [] [] h
  unfold Home at hrun
  rw [five_simState] at hrun
  exact ⟨_, (runsToWith_unbounded_iff _ _).mp (bigStep_iff_runsToWith.mp hrun),
    ⟨rfl, five_cell [0, 0, u.c1, u.c2, 0] 0, five_cell [0, 0, u.c1, u.c2, 0] 2,
      five_cell [0, 0, u.c1, u.c2, 0] 3⟩, rfl⟩

/-- The program halts exactly when the machine does. -/
theorem small_halts_iff (m : Minsky.Program) (x y : Nat) :
    halts (compile m) (simState ⟨0, x, y⟩) ↔ ∃ u, Minsky.RunsTo m ⟨0, x, y⟩ u := by
  constructor
  · rintro ⟨n, hn⟩
    rcases RunsTo_of_haltsWithin n _ _ hn with ⟨t, ht⟩
    rw [← five_simState] at ht
    exact runsTo_of_run m [] [] (bigStep_iff_runsToWith.mpr ((runsToWith_unbounded_iff _ _).mpr ht))
  · rintro ⟨u, hu⟩
    rcases small_runs m hu with ⟨t, ht, _⟩
    rcases run_of_RunsTo _ t ht with ⟨n, _, hsteps⟩
    exact ⟨n + 1, by unfold haltsWithin; rw [hsteps]; exact Nat.lt_succ_self n⟩

section Frames

/-- Repeating `-` does not move the pointer. -/
theorem disp_replicate_dec_val : ∀ n : Nat, disp (List.replicate n .dec_val) = some (0, 0, 0)
  | 0 => by rw [List.replicate_zero, disp]
  | n + 1 => by rw [List.replicate_succ, disp, disp_replicate_dec_val n]

variable {q W : Int} (hq : 0 ≤ q) (hW : q ≤ W)

include hq hW

/-- Going to a cell, staying on it, and coming back. -/
theorem frame_atCell {p : Program} (h : Frame p q q W) : Frame (atCell q p) 0 0 W :=
  fapp (fapp (frame_movePtr 0 q W (by omega) hq (by omega) hW) h)
    (frame_movePtr q 0 W hq (by omega) hW (by omega))

/-- A loop on a cell. -/
theorem frame_whileCell {body : Program} (h : Frame body 0 0 W) :
    Frame (whileCell q body) 0 0 W :=
  frame_atCell hq hW (frame_loop _ q W (fapp (fapp
    (frame_movePtr q 0 W hq (by omega) hW (by omega)) h)
    (frame_movePtr 0 q W (by omega) hq (by omega) hW)) hq hW)

/-- Adding a constant to a cell. -/
theorem frame_incsAt (k : Nat) : Frame (incsAt q k) 0 0 W :=
  frame_atCell hq hW ⟨0, 0, 0, disp_replicate_inc_val k, by omega, by omega, by omega⟩

/-- Subtracting a constant from a cell. -/
theorem frame_decsAt (k : Nat) : Frame (decsAt q k) 0 0 W :=
  frame_atCell hq hW ⟨0, 0, 0, disp_replicate_dec_val k, by omega, by omega, by omega⟩

end Frames

/-- The conditional stays in the five cells. -/
theorem frame_decrement {q : Int} (hq : 0 ≤ q) (hq4 : q ≤ 4) (z n : Nat) :
    Frame (decrement q z n) 0 0 4 := by
  have h1 : (0 : Int) ≤ 1 ∧ (1 : Int) ≤ 4 := by decide
  have h4 : (0 : Int) ≤ 4 ∧ (4 : Int) ≤ 4 := by decide
  exact fapp (frame_incsAt h4.1 h4.2 _) (fapp (frame_whileCell hq hq4
    (fapp (frame_decsAt hq hq4 _) (fapp (frame_decsAt h4.1 h4.2 _) (fapp (frame_incsAt h4.1 h4.2 _)
      (frame_whileCell hq hq4 (fapp (frame_decsAt hq hq4 _) (frame_incsAt h1.1 h1.2 _)))))))
    (frame_whileCell h1.1 h1.2 (fapp (frame_decsAt h1.1 h1.2 _) (frame_incsAt hq hq4 _))))

/-- So does the dispatch. -/
theorem frame_dispatch : ∀ m : Minsky.Program, Frame (dispatch m) 0 0 4
  | [] => frame_whileCell (by decide) (by decide) (frame_decsAt (by decide) (by decide) _)
  | instr :: rest => by
      have hexec : Frame (execute instr) 0 0 4 := match instr with
        | .inc1 _ => fapp (frame_incsAt (by decide) (by decide) _)
            (frame_incsAt (by decide) (by decide) _)
        | .inc2 _ => fapp (frame_incsAt (by decide) (by decide) _)
            (frame_incsAt (by decide) (by decide) _)
        | .jzdec1 z n => frame_decrement (by decide) (by decide) z n
        | .jzdec2 z n => frame_decrement (by decide) (by decide) z n
        | .halt => ⟨0, 0, 0, by rw [execute, disp], by decide, by decide, by decide⟩
      exact fapp (frame_incsAt (by decide) (by decide) _) (fapp
        (frame_whileCell (by decide) (by decide) (fapp (frame_decsAt (by decide) (by decide) _)
          (fapp (frame_decsAt (by decide) (by decide) _) (frame_dispatch rest))))
        (frame_whileCell (by decide) (by decide)
          (fapp (frame_decsAt (by decide) (by decide) _) hexec)))

/-- So does the whole program. -/
theorem frame_compile (m : Minsky.Program) : Frame (compile m) 0 0 4 :=
  frame_whileCell (by decide) (by decide) (fapp (frame_decsAt (by decide) (by decide) _)
    (fapp (frame_dispatch m) (frame_whileCell (by decide) (by decide)
      (fapp (frame_decsAt (by decide) (by decide) _) (frame_incsAt (by decide) (by decide) _)))))

end Small

end LeanBF
