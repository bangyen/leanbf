/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Runner
import LeanBF.Theory.Interpreter

/-!
# The Run Loop Is Correct

The `leanbf` command runs a program in rounds, emptying the output after each
one. This module proves that doing so changes nothing: the rounds end exactly
when the program halts, and what they wrote, joined up, is its output.

Emptying the output is harmless because no command reads it, which is
`step_addOutput`: older output can be set aside and put back afterwards.

## Main definitions

* `addOutput`: Put older output back underneath a state's own.

## Theorems

* `addOutput_addOutput`: Putting output back twice is putting it back once.
* `runSteps_eq_iterate`: Running for `n` steps is `advance` iterated.
* `step_addOutput`: A step ignores older output.
* `iterate_addOutput`: So does any number of them.
* `runRounds_eq_iterate`: Rounds are one long run with its output set aside.
* `runRounds_output`: The rounds leave no output behind.
* `iterate_halted_mono`: A halted run stays halted.
* `runRounds_correct`: The rounds end with a given output exactly when the
  program halts with it.
-/

namespace LeanBF

/-- Put older output back underneath a state's own. -/
def addOutput (o : List Nat) (s : FinState) : FinState :=
  { s with output := s.output ++ o }

/-- Output put back twice is put back once, the older part underneath. -/
theorem addOutput_addOutput (a b : List Nat) (s : FinState) :
    addOutput a (addOutput b s) = addOutput (b ++ a) s :=
  congrArg (fun o => { s with output := o }) (List.append_assoc s.output b a)

/-- Running for `n` steps is `advance` iterated. -/
theorem runSteps_eq_iterate : ∀ (n : Nat) (prog : Program) (s : FinState),
    runSteps n prog s = advance^[n] (prog, s)
  | 0, _, _ => rfl
  | n + 1, [], s =>
      (Function.iterate_fixed (show advance ([], s) = ([], s) from rfl) (n + 1)).symm
  | n + 1, i :: rest, s => by
      have hadv : advance (i :: rest, s) = stepCons i rest s := by
        unfold advance
        rw [step_cons, Option.getD_some]
      rw [Function.iterate_succ_apply, hadv, runSteps, step_cons]
      exact runSteps_eq_iterate n _ _

/-- No command reads the output, so a step ignores what was there before. -/
theorem step_addOutput (prog : Program) (s : FinState) (o : List Nat) :
    FinState.step prog (addOutput o s) =
      (FinState.step prog s).map fun c => (c.1, addOutput o c.2) := by
  match prog with
  | [] | .inc_ptr :: _ | .dec_ptr :: _ | .inc_val :: _ | .dec_val :: _ | .read :: _
  | .write :: _ => rfl
  | .loop body :: rest =>
      change (if s.cell = 0 then _ else _) = Option.map _ (if s.cell = 0 then _ else _)
      by_cases h : s.cell = 0
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; rfl

/-- Any number of steps ignores what was there before. -/
theorem iterate_addOutput (o : List Nat) : ∀ (n : Nat) (c : Program × FinState),
    advance^[n] (c.1, addOutput o c.2) =
      ((advance^[n] c).1, addOutput o (advance^[n] c).2)
  | 0, _ => rfl
  | n + 1, c => by
      have hadv : advance (c.1, addOutput o c.2) =
          ((advance c).1, addOutput o (advance c).2) := by
        unfold advance
        rw [step_addOutput]
        cases FinState.step c.1 c.2 <;> rfl
      rw [Function.iterate_succ_apply, hadv, iterate_addOutput o n, Function.iterate_succ_apply]

/-- `k` rounds are one run of `k * size` steps, with the output set aside. -/
theorem runRounds_eq_iterate (size : Nat) : ∀ (k : Nat) (prog : Program) (s : FinState),
    advance^[k * size] (prog, s) =
      ((runRounds size k prog s).2.1,
        addOutput (runRounds size k prog s).1.reverse (runRounds size k prog s).2.2)
  | 0, prog, s => by
      rw [Nat.zero_mul]
      change (prog, s) = (prog, { s with output := s.output ++ [] })
      rw [List.append_nil]
  | k + 1, prog, s => by
      rw [Nat.succ_mul, Function.iterate_add_apply, ← runSteps_eq_iterate size]
      have hc := iterate_addOutput (runSteps size prog s).2.output (k * size)
        ((runSteps size prog s).1, { (runSteps size prog s).2 with output := [] })
      refine hc.trans ?_
      rw [runRounds_eq_iterate size k]
      refine congrArg (Prod.mk _) ((addOutput_addOutput _ _ _).trans ?_)
      refine congrArg (fun o => addOutput o _) (Eq.symm ?_)
      exact List.reverse_append.trans (congrArg _ (List.reverse_reverse _))

/-- The rounds hand over everything, leaving no output behind. -/
theorem runRounds_output (size : Nat) : ∀ (k : Nat) (prog : Program) (s : FinState),
    s.output = [] → (runRounds size k prog s).2.2.output = []
  | 0, _, _, h => h
  | k + 1, _, _, _ => runRounds_output size k _ _ rfl

/-- Once halted, a run stays halted. -/
theorem iterate_halted_mono {m n : Nat} (hmn : m ≤ n) (c : Program × FinState)
    (h : (advance^[m] c).1 = []) : (advance^[n] c).1 = [] := by
  rcases Nat.exists_eq_add_of_le' hmn with ⟨k, rfl⟩
  rw [Function.iterate_add_apply]
  generalize advance^[m] c = d at h
  rcases d with ⟨p, s⟩
  change p = [] at h
  rw [h, Function.iterate_fixed (show advance ([], s) = ([], s) from rfl) k]

/-- The rounds are correct: started on a blank tape, some number of them
    finishes the program having written `out` exactly when the program halts
    with output `out`. (`State.output` holds the latest first.) -/
theorem runRounds_correct {size : Nat} (hsize : 0 < size) (prog : Program)
    (input out : List Nat) :
    (∃ k, (runRounds size k prog (FinState.ofInput input)).2.1 = [] ∧
        (runRounds size k prog (FinState.ofInput input)).1 = out) ↔
      ∃ t, RunsTo (prog, { State.mkEmpty with input := input }) t ∧
        t.output.reverse = out := by
  -- Rounds that finish give a run with the output they wrote.
  have hsound : ∀ k, (runRounds size k prog (FinState.ofInput input)).2.1 = [] →
      ∃ t, RunsTo (prog, { State.mkEmpty with input := input }) t ∧
        t.output.reverse = (runRounds size k prog (FinState.ofInput input)).1 := by
    intro k hk
    have hiter := runRounds_eq_iterate size k prog (FinState.ofInput input)
    have hrun := runWithin_eq_iterate (k * size) prog (FinState.ofInput input)
    rw [hiter, if_pos hk] at hrun
    refine ⟨_, (FinState.runsTo_ofInput_iff _ _ _).mpr ⟨_, _, hrun, rfl⟩, ?_⟩
    change ((runRounds size k prog (FinState.ofInput input)).2.2.output ++ _).reverse = _
    rw [runRounds_output size k prog _ rfl, List.nil_append, List.reverse_reverse]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hsound k hk
  · rintro ⟨t, ht, rfl⟩
    rcases (FinState.runsTo_ofInput_iff _ _ _).mp ht with ⟨n, u, hu, _⟩
    have hn : (advance^[n] (prog, FinState.ofInput input)).1 = [] := by
      rw [runWithin_eq_iterate] at hu
      by_contra h
      rw [if_neg h] at hu
      cases hu
    -- A round is at least one step, so `n` rounds are enough.
    have hk := iterate_halted_mono (Nat.le_mul_of_pos_right n hsize) _ hn
    rw [runRounds_eq_iterate] at hk
    rcases hsound n hk with ⟨t', ht', hout⟩
    rw [runsTo_deterministic _ _ _ ht' ht] at hout
    exact ⟨n, hk, hout.symm⟩

end LeanBF
