/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.BigStep
import LeanBF.Theory.Interpreter
import Mathlib.Computability.Halting

/-!
# Evaluating Programs with Any Cells

`Theory.Computability` shows that a `Partrec` function runs every program with
unbounded cells. This is the same search for any cell arithmetic that is
primitive recursive, which includes bytes and bits.

## Main definitions

* `evalWith`: What a program outputs from a blank tape, if it halts.

## Theorems

* `mem_evalWith_iff`: `evalWith` returns the outputs of halting runs.
* `evalWith_partrec`: One `Partrec` function runs every program.
* `haltingWith_semidecidable`: Halting is recursively enumerable.
-/

namespace LeanBF

/-- What a program outputs with the given cells, latest first, when run from a
    blank tape; undefined if it does not halt. -/
def evalWith (cells : Cells) (p : Program) (l : List Nat) : Part (List Nat) :=
  Nat.rfindOpt fun n =>
    if ((advanceWith cells)^[n] (p, FinState.ofInput l)).1 = [] then
      some ((advanceWith cells)^[n] (p, FinState.ofInput l)).2.output else none

/-- `evalWith` returns exactly the outputs of halting runs. -/
theorem mem_evalWith_iff (cells : Cells) (p : Program) (l out : List Nat) :
    out ∈ evalWith cells p l ↔
      ∃ t, RunsToWith cells (p, { State.mkEmpty with input := l }) t ∧ t.output = out := by
  -- Whatever the search returns is some halting run's output.
  have hsound : ∀ o ∈ evalWith cells p l,
      ∃ t, RunsToWith cells (p, { State.mkEmpty with input := l }) t ∧ t.output = o := by
    intro o ho
    rcases Nat.rfindOpt_spec ho with ⟨n, hn⟩
    by_cases h : ((advanceWith cells)^[n] (p, FinState.ofInput l)).1 = []
    · rw [if_pos h] at hn
      have hrun := runsToWith_of_iterate cells n (p, FinState.ofInput l) h
      rw [FinState.toState_ofInput] at hrun
      exact ⟨_, hrun, Option.some.inj hn⟩
    · rw [if_neg h] at hn
      cases hn
  refine ⟨hsound out, ?_⟩
  rintro ⟨t, ht, hout⟩
  rcases iterate_of_runsToWith cells _ t ht (FinState.ofInput l)
    (FinState.toState_ofInput l).symm with ⟨n, hn, _⟩
  have hdom : (evalWith cells p l).Dom :=
    Nat.rfindOpt_dom.mpr ⟨n, _, if_pos hn⟩
  -- The run is unique, so the search returns this output and no other.
  rcases Part.dom_iff_mem.mp hdom with ⟨o, ho⟩
  rcases hsound o ho with ⟨t', ht', hout'⟩
  rw [runsToWith_deterministic ht' ht, hout] at hout'
  rw [hout']
  exact ho

/-- One `Partrec` function runs every program on every input. -/
theorem evalWith_partrec {cells : Cells} (h : cells.IsPrimrec) : Partrec₂ (evalWith cells) := by
  have hrun : Primrec fun a : (Program × List Nat) × Nat =>
      (advanceWith cells)^[a.2] (a.1.1, FinState.ofInput a.1.2) :=
    Primrec.nat_iterate Primrec.snd ((Primrec.fst.comp Primrec.fst).pair
      (ofInput_primrec.comp (Primrec.snd.comp Primrec.fst)))
      ((advance_primrec h).comp Primrec.snd)
  exact Partrec.rfindOpt (Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp hrun) (Primrec.const []))
    (Primrec.option_some.comp (output_primrec.comp (Primrec.snd.comp hrun)))
    (Primrec.const none)).to₂.to_comp

/-- Halting is semidecidable, over all programs and inputs. -/
theorem haltingWith_semidecidable {cells : Cells} (h : cells.IsPrimrec) :
    REPred fun c : Program × List Nat =>
      ∃ t, RunsToWith cells (c.1, { State.mkEmpty with input := c.2 }) t := by
  refine (Partrec.dom_re (evalWith_partrec h)).of_eq fun c => ?_
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨out, hout⟩
    rcases (mem_evalWith_iff cells _ _ out).mp hout with ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t.output, (mem_evalWith_iff cells _ _ _).mpr ⟨t, ht, rfl⟩⟩

end LeanBF
