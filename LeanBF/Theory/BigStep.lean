/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Cells
import Mathlib.Data.Int.Basic

/-!
# Whole Runs, by the Shape of the Program

`RunsToWith` follows a program one command at a time, unrolling a loop into
its body and itself. For proving what a program does it is easier to follow
its shape: a sequence runs its parts in turn, and a loop runs its body whole
and then itself again. `BigStep` is that description, and it has the same
runs.

Its use is in both directions. Building a `BigStep` says what a program does.
Taking one apart, with `bigStep_append_inv` and determinism, says what must
have happened if a program halted.

## Main definitions

* `cmdEffect`: What a single command does, for anything but a loop.
* `BigStep`: A program runs from one state to another and halts.

## Theorems

* `stepWith_cons`: A step on a command that is not a loop.
* `bigStep_append`: Runs compose.
* `bigStep_append_inv`: A run of a sequence is a run of each part.
* `stepWith_append`: A step ignores what comes later in the program.
* `runsToWith_append`: `RunsToWith` composes too.
* `runsToWith_deterministic`: A program has at most one halting state.
* `bigStep_iff_runsToWith`: The two descriptions have the same runs.
* `bigStep_deterministic`: So `BigStep` is deterministic as well.
-/

namespace LeanBF

/-- What a single command does to the state, or `none` for a loop. -/
def cmdEffect (cells : Cells) (s : State) : Instruction → Option State
  | .inc_ptr => some s.incPtr
  | .dec_ptr => some s.decPtr
  | .inc_val => some (s.modifyCell cells.incr)
  | .dec_val => some (s.modifyCell cells.decr)
  | .read => some { s with
      tape := fun i => if i = s.ptr then cells.store (s.input.headD 0) else s.tape i
      input := s.input.tail }
  | .write => some { s with output := s.currentVal :: s.output }
  | .loop _ => none

/-- The program runs from the first state to the second and halts there. -/
inductive BigStep (cells : Cells) : Program → State → State → Prop where
  | nil (s : State) : BigStep cells [] s s
  | cmd {i : Instruction} {rest : Program} {s s' t : State} :
      cmdEffect cells s i = some s' → BigStep cells rest s' t → BigStep cells (i :: rest) s t
  | skip {body rest : Program} {s t : State} :
      s.currentVal = 0 → BigStep cells rest s t → BigStep cells (.loop body :: rest) s t
  | again {body rest : Program} {s u t : State} :
      s.currentVal ≠ 0 → BigStep cells body s u → BigStep cells (.loop body :: rest) u t →
        BigStep cells (.loop body :: rest) s t

/-- A step on a command that is not a loop is that command's effect. -/
theorem stepWith_cons {cells : Cells} {i : Instruction} {s s' : State}
    (h : cmdEffect cells s i = some s') (rest : Program) :
    stepWith cells (i :: rest) s = some (rest, s') := by
  cases i <;> first
    | exact congrArg (fun o => Option.map (fun t => (rest, t)) o) h
    | cases h

/-- Runs compose. -/
theorem bigStep_append {cells : Cells} {p q : Program} {s u t : State}
    (hp : BigStep cells p s u) (hq : BigStep cells q u t) : BigStep cells (p ++ q) s t := by
  induction hp with
  | nil s => exact hq
  | cmd h _ ih => exact .cmd h (ih hq)
  | skip h _ ih => exact .skip h (ih hq)
  | again h hbody _ _ ih => exact .again h hbody (ih hq)

/-- A run of a sequence is a run of each part. -/
theorem bigStep_append_inv {cells : Cells} {r : Program} {s t : State}
    (h : BigStep cells r s t) : ∀ p q : Program, r = p ++ q →
      ∃ u, BigStep cells p s u ∧ BigStep cells q u t := by
  induction h with
  | nil s =>
      intro p q hr
      rcases List.append_eq_nil_iff.mp hr.symm with ⟨rfl, rfl⟩
      exact ⟨s, .nil s, .nil s⟩
  | cmd h hrest ih =>
      intro p q hr
      cases p with
      | nil =>
          rw [List.nil_append] at hr
          subst hr
          exact ⟨_, .nil _, .cmd h hrest⟩
      | cons j p =>
          rcases List.cons.inj hr with ⟨rfl, hr'⟩
          rcases ih p q hr' with ⟨u, hu, ht⟩
          exact ⟨u, .cmd h hu, ht⟩
  | skip h hrest ih =>
      intro p q hr
      cases p with
      | nil =>
          rw [List.nil_append] at hr
          subst hr
          exact ⟨_, .nil _, .skip h hrest⟩
      | cons j p =>
          rcases List.cons.inj hr with ⟨rfl, hr'⟩
          rcases ih p q hr' with ⟨u, hu, ht⟩
          exact ⟨u, .skip h hu, ht⟩
  | again h hbody hrest _ ih =>
      intro p q hr
      cases p with
      | nil =>
          rw [List.nil_append] at hr
          subst hr
          exact ⟨_, .nil _, .again h hbody hrest⟩
      | cons j p =>
          rcases List.cons.inj hr with ⟨rfl, hr'⟩
          rcases ih (_ :: p) q (congrArg _ hr') with ⟨u, hu, ht⟩
          exact ⟨u, .again h hbody hu, ht⟩

/-- A step ignores what comes later in the program. -/
theorem stepWith_append {cells : Cells} {p p' : Program} {s s' : State}
    (h : stepWith cells p s = some (p', s')) (q : Program) :
    stepWith cells (p ++ q) s = some (p' ++ q, s') := by
  match p with
  | [] => cases h
  | .loop body :: rest =>
      change (if s.currentVal = 0 then _ else _) = _ at h
      change (if s.currentVal = 0 then _ else _) = _
      by_cases h0 : s.currentVal = 0
      · rw [if_pos h0] at h ⊢
        cases h
        rfl
      · rw [if_neg h0] at h ⊢
        cases h
        exact congrArg (fun l => some (l, s)) (List.append_assoc _ rest q).symm
  | .inc_ptr :: _ | .dec_ptr :: _ | .inc_val :: _ | .dec_val :: _ | .read :: _
  | .write :: _ => cases h; rfl

/-- `RunsToWith` composes. -/
theorem runsToWith_append {cells : Cells} {c : Program × State} {u t : State} {q : Program}
    (hp : RunsToWith cells c u) (hq : RunsToWith cells (q, u) t) :
    RunsToWith cells (c.1 ++ q, c.2) t := by
  induction hp with
  | halt s => exact hq
  | step p s s' p' u hstep _ ih => exact .step _ _ _ _ _ (stepWith_append hstep q) (ih hq)

/-- A program has at most one halting state. -/
theorem runsToWith_deterministic {cells : Cells} {c : Program × State} {t t' : State}
    (h : RunsToWith cells c t) (h' : RunsToWith cells c t') : t = t' := by
  induction h with
  | halt s =>
      cases h' with
      | halt => rfl
      | step _ _ _ _ _ hstep => cases hstep
  | step p s s' p' t hstep _ ih =>
      cases h' with
      | halt => cases hstep
      | step _ _ _ _ _ hstep' hrest' =>
          cases Option.some.inj (hstep.symm.trans hstep')
          exact ih hrest'

/-- The two descriptions have the same runs. -/
theorem bigStep_iff_runsToWith {cells : Cells} {p : Program} {s t : State} :
    BigStep cells p s t ↔ RunsToWith cells (p, s) t := by
  constructor
  · intro h
    induction h with
    | nil s => exact .halt s
    | cmd h _ ih => exact .step _ _ _ _ _ (stepWith_cons h _) ih
    | skip h _ ih => exact .step _ _ _ _ _ (if_pos h) ih
    | again h _ _ ihb ih =>
        refine .step _ _ _ _ _ (if_neg h) ?_
        rw [List.append_assoc]
        exact runsToWith_append ihb ih
  · intro h
    generalize hc : (p, s) = c at h
    induction h generalizing p s with
    | halt s => cases hc; exact .nil _
    | step p₀ s₀ s' p' t hstep _ ih =>
        cases hc
        have hrest := ih rfl
        match p₀ with
        | [] => cases hstep
        | .loop body :: rest =>
            change (if s₀.currentVal = 0 then _ else _) = _ at hstep
            by_cases h0 : s₀.currentVal = 0
            · rw [if_pos h0] at hstep
              cases hstep
              exact .skip h0 hrest
            · rw [if_neg h0] at hstep
              cases hstep
              rcases bigStep_append_inv hrest body (.loop body :: rest)
                (List.append_assoc _ _ _) with ⟨u, hu, ht⟩
              exact .again h0 hu ht
        | .inc_ptr :: _ | .dec_ptr :: _ | .inc_val :: _ | .dec_val :: _ | .read :: _
        | .write :: _ => cases hstep; exact .cmd rfl hrest

/-- `BigStep` is deterministic. -/
theorem bigStep_deterministic {cells : Cells} {p : Program} {s t t' : State}
    (h : BigStep cells p s t) (h' : BigStep cells p s t') : t = t' :=
  runsToWith_deterministic (bigStep_iff_runsToWith.mp h) (bigStep_iff_runsToWith.mp h')

end LeanBF
