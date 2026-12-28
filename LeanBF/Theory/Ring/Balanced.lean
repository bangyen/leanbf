/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Displacement
import LeanBF.Theory.Ring.Agree
import LeanBF.Theory.Ring.Decidable

/-!
# Balanced Programs on a Ring

`Theory.Displacement` bounds how far a program can move the pointer, whenever
each of its loops has a body that ends where it started. Such a program stays
within a fixed row of cells, so a ring at least that long serves it as well as
the unbounded tape does (`ring_agrees_of_frame`).

This also says what programs with small cells must look like. One whose loops
are all balanced uses finitely many cells of finitely many values, so its
halting is decidable (`balanced_halting_decidable`). A program that computes
everything with bytes must therefore have a loop that moves (`disp_eq_none`).

## Theorems

* `step_of_stepWith`: A step moves the pointer the same way for any cells.
* `disp_iterate`: The bounds hold after any number of steps.
* `staysWithin_of_disp`: The pointer stays within the bounds.
* `ring_agrees_of_frame`: A framed program does the same on a ring.
* `ring_halts_of_frame`: It halts there exactly when it does on the tape.
* `balanced_halting_decidable`: Halting of a balanced program is decidable with
  bounded cells.
* `disp_eq_none`: A program of undecidable halting has an unbalanced loop.
-/

namespace LeanBF

namespace RingState

variable {cells : Cells}

/-- Whatever the cells, a step does to the program and the pointer what it
    does with unbounded ones. -/
theorem step_of_stepWith {p p' : Program} {s s' : State}
    (h : LeanBF.stepWith cells p s = some (p', s')) :
    ∃ s'', step p s = some (p', s'') ∧ s''.ptr = s'.ptr := by
  match p with
  | [] => cases h
  | .inc_ptr :: _ | .dec_ptr :: _ | .inc_val :: _ | .dec_val :: _ | .write :: _ =>
      cases h
      exact ⟨_, rfl, rfl⟩
  | .read :: _ =>
      cases h
      rcases s with ⟨ptr, tape, _ | ⟨x, xs⟩, output⟩ <;> exact ⟨_, rfl, rfl⟩
  | .loop body :: rest =>
      change (if s.currentVal = 0 then some (rest, s)
        else some (body ++ [.loop body] ++ rest, s)) = _ at h
      change ∃ s'', (if s.currentVal = 0 then some (rest, s)
        else some (body ++ [.loop body] ++ rest, s)) = _ ∧ _
      exact ⟨s', h, rfl⟩

/-- After any number of steps the program left is still bounded, by bounds no
    wider than the first. -/
theorem disp_iterate {p : Program} {n lo hi : Int} (hd : disp p = some (n, lo, hi))
    (s : State) : ∀ k, ∃ n' lo' hi',
      disp ((tapeAdvance cells)^[k] (p, s)).1 = some (n', lo', hi') ∧
        ((tapeAdvance cells)^[k] (p, s)).2.ptr + hi' ≤ s.ptr + hi ∧
          s.ptr + lo ≤ ((tapeAdvance cells)^[k] (p, s)).2.ptr + lo'
  | 0 => ⟨n, lo, hi, hd, Int.le_refl _, Int.le_refl _⟩
  | k + 1 => by
      rcases disp_iterate hd s k with ⟨n', lo', hi', hd', hhi, hlo⟩
      rw [Function.iterate_succ_apply']
      generalize (tapeAdvance cells)^[k] (p, s) = c at hd' hhi hlo ⊢
      rcases c with ⟨q, u⟩
      cases hstep : LeanBF.stepWith cells q u with
      | none =>
          unfold tapeAdvance
          rw [hstep]
          exact ⟨n', lo', hi', hd', hhi, hlo⟩
      | some c' =>
          rcases c' with ⟨q', u'⟩
          rcases step_of_stepWith hstep with ⟨u'', hstep', hptr⟩
          rcases step_disp q u q' u'' hstep' n' lo' hi' hd' with ⟨n'', lo'', hi'', hd'', h1, h2⟩
          rw [hptr] at h1 h2
          unfold tapeAdvance
          rw [hstep]
          exact ⟨n'', lo'', hi'', hd'', Int.le_trans h1 hhi, Int.le_trans hlo h2⟩

/-- The pointer stays within the bounds, for any cells. -/
theorem staysWithin_of_disp {p : Program} {n lo hi : Int} (hd : disp p = some (n, lo, hi))
    (s : State) {start : Int} {size : Nat} (hlo : start ≤ s.ptr + lo)
    (hhi : s.ptr + hi < start + size) : StaysWithin cells start size (p, s) := by
  intro k
  rcases disp_iterate (cells := cells) hd s k with ⟨n', lo', hi', hd', h1, h2⟩
  have hb := disp_brackets _ _ _ _ hd'
  omega

/-- A program that stays in cells `0` to `W` does the same on a ring with at
    least that many cells. -/
theorem ring_agrees_of_frame {p : Program} {b : Int} {W size : Nat} (hf : Frame p 0 b W)
    (hsize : W < size) (l out : List Nat) :
    (∃ t, RunsToWith cells (p, { State.mkEmpty with input := l }) t ∧ t.output = out) ↔
      ∃ t, RingRunsTo cells (p, blank size l) t ∧ t.output = out := by
  rcases hf with ⟨n, lo, hi, hd, _, hlo, hhi⟩
  refine ring_agrees (lo := 0) (staysWithin_of_disp hd _ ?_ ?_) out
  · change 0 ≤ (0 : Int) + lo
    exact hlo
  · change (0 : Int) + hi < 0 + size
    omega

/-- So it halts on the ring exactly when it halts on the tape. -/
theorem ring_halts_of_frame {p : Program} {b : Int} {W size : Nat} (hf : Frame p 0 b W)
    (hsize : W < size) (l : List Nat) :
    (∃ t, RunsToWith cells (p, { State.mkEmpty with input := l }) t) ↔
      ∃ t, RingRunsTo cells (p, blank size l) t :=
  ⟨fun ⟨t, ht⟩ => ((ring_agrees_of_frame hf hsize l _).mp ⟨t, ht, rfl⟩).imp fun _ h => h.1,
    fun ⟨t, ht⟩ => ((ring_agrees_of_frame hf hsize l _).mpr ⟨t, ht, rfl⟩).imp fun _ h => h.1⟩

end RingState

open RingState

/-- With bounded cells, whether a balanced program halts is decidable from its
    input, even on the unbounded tape. -/
theorem balanced_halting_decidable {bound : Nat} {cells : Cells} (hp : cells.IsPrimrec)
    (hc : cells.BoundedBy bound) {p : Program} (hd : disp p ≠ none) :
    ComputablePred fun l : List Nat =>
      ∃ t, RunsToWith cells (p, { State.mkEmpty with input := l }) t := by
  rcases Option.ne_none_iff_exists'.mp hd with ⟨⟨n, lo, hi⟩, hd⟩
  have hb := disp_brackets _ _ _ _ hd
  have hring : ∀ l : List Nat, (∃ t, RunsToWith cells (p, { State.mkEmpty with input := l }) t) ↔
      ∃ t, RingRunsTo cells (p, blank (hi - lo + 1).toNat l) t := by
    intro l
    have h := ring_agrees (cells := cells) (lo := lo) (size := (hi - lo + 1).toNat)
      (staysWithin_of_disp hd { State.mkEmpty with input := l }
        (by change lo ≤ (0 : Int) + lo; omega) (by change (0 : Int) + hi < _; omega))
    exact ⟨fun ⟨t, ht⟩ => ((h _).mp ⟨t, ht, rfl⟩).imp fun _ h => h.1,
      fun ⟨t, ht⟩ => ((h _).mpr ⟨t, ht, rfl⟩).imp fun _ h => h.1⟩
  rcases ring_halting_decidable hp hc with ⟨hdec, hcomp⟩
  have harg : Computable fun l : List Nat => (p, l, (hi - lo + 1).toNat) :=
    ((Primrec.const p).pair (Primrec.id.pair (Primrec.const _))).to_comp
  exact ComputablePred.of_eq ⟨fun l => hdec (p, l, (hi - lo + 1).toNat), hcomp.comp harg⟩
    fun l => (hring l).symm

/-- With bounded cells, a program whose halting is undecidable has a loop that
    ends away from where it started. -/
theorem disp_eq_none {bound : Nat} {cells : Cells} (hp : cells.IsPrimrec)
    (hc : cells.BoundedBy bound) {p : Program}
    (h : ¬ ComputablePred fun l : List Nat =>
      ∃ t, RunsToWith cells (p, { State.mkEmpty with input := l }) t) : disp p = none :=
  Classical.byContradiction fun hd => h (balanced_halting_decidable hp hc hd)

end LeanBF
