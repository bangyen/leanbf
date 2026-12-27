/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Cells
import LeanBF.Core.Semantics

/-!
# Unbounded Cells Are the Original Semantics

`Core.Cells` restates the semantics with the cell arithmetic as a parameter.
With natural numbers for cells it is the original semantics, step for step
and run for run, so anything proved for every kind of cell applies to it.

## Theorems

* `stepWith_unbounded`: With unbounded cells, `stepWith` is `step`.
* `runsToWith_unbounded_iff`: So their runs are the same.
-/

namespace LeanBF

/-- With unbounded cells, `stepWith` is `step`. -/
theorem stepWith_unbounded (prog : Program) (s : State) :
    stepWith .unbounded prog s = step prog s := by
  match prog with
  | [] | .inc_ptr :: _ | .dec_ptr :: _ | .inc_val :: _ | .dec_val :: _ | .write :: _
  | .loop _ :: _ => rfl
  | .read :: _ =>
      rcases s with ⟨p, t, input, o⟩
      cases input <;> rfl

/-- With unbounded cells, the runs are those of `RunsTo`. -/
theorem runsToWith_unbounded_iff (c : Program × State) (t : State) :
    RunsToWith .unbounded c t ↔ RunsTo c t := by
  constructor
  · intro h
    induction h with
    | halt s => exact .halt s
    | step p s s' p' t hstep _ ih =>
        exact .step p s s' p' t ((stepWith_unbounded p s).symm.trans hstep) ih
  · intro h
    induction h with
    | halt s => exact .halt s
    | step p s s' p' t hstep _ ih =>
        exact .step p s s' p' t ((stepWith_unbounded p s).trans hstep) ih

end LeanBF
