/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Runner
import LeanBF.Theory.FinState
import Mathlib.Logic.Function.Iterate

/-!
# The Run Loop Is Correct

The `leanbf` command runs a program in rounds, emptying the output after each
one. This module proves that doing so changes nothing: the rounds end exactly
when the program halts, and what they wrote, joined up, is its output.

Emptying the output is harmless because no command reads it, which is
`stepWith_addOutput`: older output can be set aside and put back afterwards.

None of this looks at what `+` and `-` do, so it is proved once, for any cell
arithmetic. That covers the command with and without `--wrap`.

## Main definitions

* `advanceWith`: One step on a configuration, standing still once halted.
* `addOutput`: Put older output back underneath a state's own.

## Theorems

* `addOutput_addOutput`: Putting output back twice is putting it back once.
* `iterate_halted`: A halted run stays where it is.
* `runSteps_eq_iterate`: Running for `n` steps is `advanceWith` iterated.
* `stepWith_addOutput`: A step ignores older output.
* `iterate_addOutput`: So does any number of them.
* `runRounds_eq_iterate`: Rounds are one long run with its output set aside.
* `runRounds_output`: The rounds leave no output behind.
* `runsToWith_of_iterate`: Steps that spend the program are a run.
* `iterate_of_runsToWith`: Every run is some number of steps.
* `runRoundsWith_correct`: The rounds end with a given output exactly when the
  program halts with it, for any cells.
* `runRounds_correct`: The same for unbounded cells, in terms of `RunsTo`.
-/

namespace LeanBF

/-- One step on a configuration, leaving a halted one where it is. -/
def advanceWith (cells : Cells) (c : Program × FinState) : Program × FinState :=
  (FinState.stepWith cells c.1 c.2).getD c

/-- Put older output back underneath a state's own. -/
def addOutput (o : List Nat) (s : FinState) : FinState :=
  { s with output := s.output ++ o }

/-- Output put back twice is put back once, the older part underneath. -/
theorem addOutput_addOutput (a b : List Nat) (s : FinState) :
    addOutput a (addOutput b s) = addOutput (b ++ a) s :=
  congrArg (fun o => { s with output := o }) (List.append_assoc s.output b a)

/-- Once halted, a run stays where it is. -/
theorem iterate_halted (cells : Cells) {m n : Nat} (hmn : m ≤ n) (c : Program × FinState)
    (h : ((advanceWith cells)^[m] c).1 = []) :
    (advanceWith cells)^[n] c = (advanceWith cells)^[m] c := by
  rcases Nat.exists_eq_add_of_le' hmn with ⟨k, rfl⟩
  rw [Function.iterate_add_apply]
  generalize (advanceWith cells)^[m] c = d at h
  rcases d with ⟨p, s⟩
  change p = [] at h
  rw [h]
  exact Function.iterate_fixed (show advanceWith cells ([], s) = ([], s) from rfl) k

/-- Running for `n` steps is `advanceWith` iterated. -/
theorem runSteps_eq_iterate (cells : Cells) : ∀ (n : Nat) (prog : Program) (s : FinState),
    runSteps cells n prog s = (advanceWith cells)^[n] (prog, s)
  | 0, _, _ => rfl
  | n + 1, [], s =>
      (iterate_halted cells (Nat.zero_le (n + 1)) ([], s) rfl).symm
  | n + 1, i :: rest, s => by
      rw [Function.iterate_succ_apply, runSteps]
      cases h : FinState.stepWith cells (i :: rest) s with
      | none =>
          -- A nonempty program always has a step.
          have hs := FinState.stepWith_toState cells (i :: rest) s
          rw [h] at hs
          cases i <;> first | cases hs | skip
          case loop body =>
            change (if _ then some _ else some _) = none at hs
            split at hs <;> cases hs
      | some c =>
          have hadv : advanceWith cells (i :: rest, s) = c := by
            unfold advanceWith
            rw [h, Option.getD_some]
          rw [hadv]
          exact runSteps_eq_iterate cells n c.1 c.2

/-- No command reads the output, so a step ignores what was there before. -/
theorem stepWith_addOutput (cells : Cells) (prog : Program) (s : FinState) (o : List Nat) :
    FinState.stepWith cells prog (addOutput o s) =
      (FinState.stepWith cells prog s).map fun c => (c.1, addOutput o c.2) := by
  match prog with
  | [] | .inc_ptr :: _ | .dec_ptr :: _ | .inc_val :: _ | .dec_val :: _ | .read :: _
  | .write :: _ => rfl
  | .loop body :: rest =>
      change (if s.cell = 0 then _ else _) = Option.map _ (if s.cell = 0 then _ else _)
      by_cases h : s.cell = 0
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; rfl

/-- Any number of steps ignores what was there before. -/
theorem iterate_addOutput (cells : Cells) (o : List Nat) :
    ∀ (n : Nat) (c : Program × FinState),
    (advanceWith cells)^[n] (c.1, addOutput o c.2) =
      (((advanceWith cells)^[n] c).1, addOutput o ((advanceWith cells)^[n] c).2)
  | 0, _ => rfl
  | n + 1, c => by
      have hadv : advanceWith cells (c.1, addOutput o c.2) =
          ((advanceWith cells c).1, addOutput o (advanceWith cells c).2) := by
        unfold advanceWith
        rw [stepWith_addOutput]
        cases FinState.stepWith cells c.1 c.2 <;> rfl
      rw [Function.iterate_succ_apply, hadv, iterate_addOutput cells o n,
        Function.iterate_succ_apply]

/-- `k` rounds are one run of `k * size` steps, with the output set aside. -/
theorem runRounds_eq_iterate (cells : Cells) (size : Nat) :
    ∀ (k : Nat) (prog : Program) (s : FinState),
    (advanceWith cells)^[k * size] (prog, s) =
      ((runRounds cells size k prog s).2.1,
        addOutput (runRounds cells size k prog s).1.reverse
          (runRounds cells size k prog s).2.2)
  | 0, prog, s => by
      rw [Nat.zero_mul]
      change (prog, s) = (prog, { s with output := s.output ++ [] })
      rw [List.append_nil]
  | k + 1, prog, s => by
      rw [Nat.succ_mul, Function.iterate_add_apply, ← runSteps_eq_iterate cells size]
      have hc := iterate_addOutput cells (runSteps cells size prog s).2.output (k * size)
        ((runSteps cells size prog s).1, { (runSteps cells size prog s).2 with output := [] })
      refine hc.trans ?_
      rw [runRounds_eq_iterate cells size k]
      refine congrArg (Prod.mk _) ((addOutput_addOutput _ _ _).trans ?_)
      refine congrArg (fun o => addOutput o _) (Eq.symm ?_)
      exact List.reverse_append.trans (congrArg _ (List.reverse_reverse _))

/-- The rounds hand over everything, leaving no output behind. -/
theorem runRounds_output (cells : Cells) (size : Nat) :
    ∀ (k : Nat) (prog : Program) (s : FinState),
    s.output = [] → (runRounds cells size k prog s).2.2.output = []
  | 0, _, _, h => h
  | k + 1, _, _, _ => runRounds_output cells size k _ _ rfl

/-- Steps that spend the program are a run of the machine. -/
theorem runsToWith_of_iterate (cells : Cells) : ∀ (n : Nat) (c : Program × FinState),
    ((advanceWith cells)^[n] c).1 = [] →
      RunsToWith cells (c.1, c.2.toState) ((advanceWith cells)^[n] c).2.toState
  | 0, (p, s), h => by
      change p = [] at h
      rw [h]
      exact .halt _
  | n + 1, (p, s), h => by
      rw [Function.iterate_succ_apply] at h ⊢
      have ih := runsToWith_of_iterate cells n _ h
      have hs := FinState.stepWith_toState cells p s
      unfold advanceWith at h ih ⊢
      change RunsToWith cells (p, s.toState) _
      cases hc : FinState.stepWith cells p s with
      | none =>
          rw [hc] at ih
          exact ih
      | some c =>
          rw [hc] at ih hs
          exact .step _ _ _ _ _ hs ih

/-- Every run from a finite state is some number of steps. -/
theorem iterate_of_runsToWith (cells : Cells) (c : Program × State) (t : State)
    (h : RunsToWith cells c t) : ∀ s : FinState, c.2 = s.toState →
      ∃ n, ((advanceWith cells)^[n] (c.1, s)).1 = [] ∧
        ((advanceWith cells)^[n] (c.1, s)).2.toState = t := by
  induction h with
  | halt s₀ => exact fun s hs => ⟨0, rfl, hs.symm⟩
  | step p s₀ s₁ p' t hstep _ ih =>
      intro s hs
      change s₀ = s.toState at hs
      rw [hs, FinState.stepWith_toState] at hstep
      cases hc : FinState.stepWith cells p s with
      | none => rw [hc] at hstep; cases hstep
      | some c' =>
          rw [hc] at hstep
          have heq : (c'.1, c'.2.toState) = (p', s₁) := Option.some.inj hstep
          rcases ih c'.2 (congrArg Prod.snd heq).symm with ⟨n, hn, ht⟩
          have hadv : advanceWith cells (p, s) = (p', c'.2) := by
            unfold advanceWith
            rw [hc, Option.getD_some]
            exact Prod.ext (Prod.mk.inj heq).1 rfl
          refine ⟨n + 1, ?_, ?_⟩ <;> rw [Function.iterate_succ_apply, hadv]
          exacts [hn, ht]

/-- The rounds are correct, whatever a cell holds: started on a blank tape,
    some number of them finishes the program having written `out` exactly when
    the program halts with output `out`. (`State.output` holds the latest
    first.) -/
theorem runRoundsWith_correct (cells : Cells) {size : Nat} (hsize : 0 < size)
    (prog : Program) (input out : List Nat) :
    (∃ k, (runRounds cells size k prog (FinState.ofInput input)).2.1 = [] ∧
        (runRounds cells size k prog (FinState.ofInput input)).1 = out) ↔
      ∃ t, RunsToWith cells (prog, { State.mkEmpty with input := input }) t ∧
        t.output.reverse = out := by
  rw [← FinState.toState_ofInput]
  -- What the rounds wrote is the output of the state they stand for.
  have hout : ∀ k, ((advanceWith cells)^[k * size]
      (prog, FinState.ofInput input)).2.toState.output.reverse =
        (runRounds cells size k prog (FinState.ofInput input)).1 := by
    intro k
    rw [runRounds_eq_iterate]
    change ((runRounds cells size k prog (FinState.ofInput input)).2.2.output ++ _).reverse = _
    rw [runRounds_output cells size k prog _ rfl, List.nil_append, List.reverse_reverse]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨_, runsToWith_of_iterate cells (k * size) (prog, FinState.ofInput input) ?_, hout k⟩
    rw [runRounds_eq_iterate]
    exact hk
  · rintro ⟨t, ht, rfl⟩
    rcases iterate_of_runsToWith cells _ t ht _ rfl with ⟨n, hn, rfl⟩
    -- A round is at least one step, so `n` rounds are enough.
    have hstay := iterate_halted cells (Nat.le_mul_of_pos_right n hsize) _ hn
    refine ⟨n, ?_, ?_⟩
    · rw [← hstay, runRounds_eq_iterate] at hn
      exact hn
    · rw [← hout n, hstay]

/-- The rounds are correct for unbounded cells, where the runs are those that
    the computability theorems are about. -/
theorem runRounds_correct {size : Nat} (hsize : 0 < size) (prog : Program)
    (input out : List Nat) :
    (∃ k, (runRounds .unbounded size k prog (FinState.ofInput input)).2.1 = [] ∧
        (runRounds .unbounded size k prog (FinState.ofInput input)).1 = out) ↔
      ∃ t, RunsTo (prog, { State.mkEmpty with input := input }) t ∧
        t.output.reverse = out :=
  (runRoundsWith_correct .unbounded hsize prog input out).trans
    (exists_congr fun t => and_congr_left' (runsToWith_unbounded_iff _ t))

end LeanBF
