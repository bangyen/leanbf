/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Ring
import Mathlib.Data.Finite.Prod
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Interval.Finset.Nat

/-!
# Finitely Many Configurations

A program running on a ring of cells of bounded size can only ever be in
finitely many configurations, once its output is left out. The tape has a
fixed length and bounded entries, the input only gets shorter, and the code
still to run is always made of pieces of the original program.

The last of these is `exists_finite_codes`. A loop puts its body back in front
of itself, which makes the code longer, but only until the body is spent.

## Main definitions

* `Cells.BoundedBy`: The cells hold numbers below a bound.
* `CodeStep`: How a step changes the code still to run.
* `RingState.Fits`: What stays true of a state on a ring.

## Theorems

* `codeStep_append`: Code that runs last does not matter until it is reached.
* `exists_finite_codes`: Finitely many codes are reachable from a program.
* `codeStep_of_stepWith`: A step changes the code by `CodeStep`.
* `cell_lt`: The current cell is below the bound.
* `fits_setCell`: Writing a bounded value keeps a state fitting.
* `fits_stepWith`: So does any step.
* `finite_fits`: Finitely many states fit, with their output left out.
-/

namespace LeanBF

/-- The cells hold numbers below `bound`, whatever is read into them. -/
structure Cells.BoundedBy (cells : Cells) (bound : Nat) : Prop where
  /-- There is room for a blank cell. -/
  pos : 0 < bound
  /-- `+` stays below the bound. -/
  incr_lt : ∀ n < bound, cells.incr n < bound
  /-- `-` stays below the bound. -/
  decr_lt : ∀ n < bound, cells.decr n < bound
  /-- `,` stores a value below the bound. -/
  store_lt : ∀ n, cells.store n < bound

/-- How a step changes the code still to run: it drops the first command, or
    unrolls a loop. -/
inductive CodeStep : Program → Program → Prop where
  | drop (i : Instruction) (rest : Program) : CodeStep (i :: rest) rest
  | unroll (body rest : Program) :
      CodeStep (.loop body :: rest) (body ++ [.loop body] ++ rest)

/-- Code that runs last does not matter until it is reached. -/
theorem codeStep_append {p q r : Program} (hp : p ≠ []) (h : CodeStep (p ++ q) r) :
    ∃ p', CodeStep p p' ∧ r = p' ++ q := by
  cases p with
  | nil => exact absurd rfl hp
  | cons i rest =>
      cases h with
      | drop => exact ⟨rest, .drop i rest, rfl⟩
      | unroll body => exact ⟨_, .unroll body rest, (List.append_assoc _ rest q).symm⟩

/-- Every program has a finite set of codes around it that no step leaves. -/
theorem exists_finite_codes : ∀ p : Program,
    ∃ S : Set Program, S.Finite ∧ p ∈ S ∧ ∀ q ∈ S, ∀ r, CodeStep q r → r ∈ S
  | [] => ⟨{[]}, Set.finite_singleton _, rfl, fun q hq r h => by
      rw [Set.mem_singleton_iff.mp hq] at h; cases h⟩
  | .loop body :: rest => by
      rcases exists_finite_codes rest with ⟨S, hS, hrest, hclosed⟩
      rcases exists_finite_codes body with ⟨B, hB, hbody, hclosedB⟩
      -- The rest, and what is left of the body in front of the loop itself.
      refine ⟨S ∪ (fun q => q ++ .loop body :: rest) '' (insert [] B),
        hS.union ((hB.insert []).image _), Or.inr ⟨[], Or.inl rfl, rfl⟩, ?_⟩
      have hloop : ∀ r, CodeStep (.loop body :: rest) r →
          r ∈ S ∪ (fun q => q ++ .loop body :: rest) '' (insert [] B) := by
        intro r h
        cases h with
        | drop => exact Or.inl hrest
        | unroll => exact Or.inr ⟨body, Or.inr hbody, (List.append_assoc body [_] rest).symm⟩
      rintro q (hq | ⟨q, hq, rfl⟩) r h
      · exact Or.inl (hclosed q hq r h)
      · by_cases hnil : q = []
        · subst hnil
          exact hloop r h
        · rcases codeStep_append hnil h with ⟨q', hq', rfl⟩
          exact Or.inr ⟨q', Or.inr (hclosedB q (hq.resolve_left hnil) q' hq'), rfl⟩
  | .inc_ptr :: rest | .dec_ptr :: rest | .inc_val :: rest | .dec_val :: rest | .read :: rest
  | .write :: rest => by
      rcases exists_finite_codes rest with ⟨S, hS, hrest, hclosed⟩
      refine ⟨insert _ S, hS.insert _, Set.mem_insert _ _, ?_⟩
      rintro q (rfl | hq) r h
      · cases h
        exact Or.inr hrest
      · exact Or.inr (hclosed q hq r h)

namespace RingState

/-- A step changes the code still to run by `CodeStep`. -/
theorem codeStep_of_stepWith {cells : Cells} {p p' : Program} {s s' : RingState}
    (h : stepWith cells p s = some (p', s')) : CodeStep p p' := by
  match p with
  | [] => cases h
  | .loop body :: rest =>
      change (if s.cell = 0 then _ else _) = _ at h
      by_cases h0 : s.cell = 0
      · rw [if_pos h0] at h
        cases h
        exact .drop _ _
      · rw [if_neg h0] at h
        cases h
        exact .unroll _ _
  | .inc_ptr :: _ | .dec_ptr :: _ | .inc_val :: _ | .dec_val :: _ | .read :: _
  | .write :: _ => cases h; exact .drop _ _

/-- What stays true of a state on a ring of `size` cells with bounded entries,
    started on the input `l`. -/
structure Fits (bound size : Nat) (l : List Nat) (s : RingState) : Prop where
  /-- The pointer is on the ring. -/
  ptr_le : s.ptr ≤ size
  /-- The ring keeps its length. -/
  length_eq : s.tape.length = size
  /-- Every cell is below the bound. -/
  cell_lt : ∀ x ∈ s.tape, x < bound
  /-- The input left is the end of the input given. -/
  suffix : s.input <:+ l

variable {cells : Cells} {bound size : Nat} {l : List Nat} {s : RingState}

/-- The current cell is below the bound. -/
theorem cell_lt (hc : cells.BoundedBy bound) (h : s.Fits bound size l) : s.cell < bound := by
  unfold cell
  rw [List.getD_eq_getElem?_getD]
  cases hx : s.tape[s.ptr]? with
  | none => exact hc.pos
  | some x => exact h.cell_lt x (List.mem_of_getElem? hx)

/-- Writing a bounded value keeps a state fitting. -/
theorem fits_setCell (h : s.Fits bound size l) {v : Nat} (hv : v < bound) :
    (s.setCell v).Fits bound size l where
  ptr_le := h.ptr_le
  length_eq := List.length_set.trans h.length_eq
  cell_lt x hx := (List.mem_or_eq_of_mem_set hx).elim (h.cell_lt x) fun hxv => hxv ▸ hv
  suffix := h.suffix

/-- Any step keeps a state fitting. -/
theorem fits_stepWith (hc : cells.BoundedBy bound) (h : s.Fits bound size l) {p p' : Program}
    {s' : RingState} (hstep : stepWith cells p s = some (p', s')) : s'.Fits bound size l := by
  have hcell := cell_lt hc h
  have hptr := h.ptr_le
  have hlen := h.length_eq
  match p with
  | [] => cases hstep
  | .inc_ptr :: _ =>
      cases hstep
      refine ⟨?_, h.length_eq, h.cell_lt, h.suffix⟩
      change (if s.ptr + 1 < s.tape.length then s.ptr + 1 else 0) ≤ size
      split_ifs <;> omega
  | .dec_ptr :: _ =>
      cases hstep
      refine ⟨?_, h.length_eq, h.cell_lt, h.suffix⟩
      change (if s.ptr = 0 then s.tape.length - 1 else s.ptr - 1) ≤ size
      split_ifs <;> omega
  | .inc_val :: _ => cases hstep; exact fits_setCell h (hc.incr_lt _ hcell)
  | .dec_val :: _ => cases hstep; exact fits_setCell h (hc.decr_lt _ hcell)
  | .read :: _ =>
      cases hstep
      have hset := fits_setCell h (hc.store_lt (s.input.headD 0))
      exact ⟨hset.ptr_le, hset.length_eq, hset.cell_lt, (List.tail_suffix _).trans h.suffix⟩
  | .write :: _ => cases hstep; exact ⟨h.ptr_le, h.length_eq, h.cell_lt, h.suffix⟩
  | .loop _ :: _ =>
      change (if s.cell = 0 then _ else _) = _ at hstep
      split_ifs at hstep <;> cases hstep <;> exact h

/-- Finitely many states fit, once their output is left out. -/
theorem finite_fits (bound size : Nat) (l : List Nat) :
    {s : RingState | s.Fits bound size l ∧ s.output = []}.Finite := by
  have htape : {t : List Nat | t.length = size ∧ ∀ x ∈ t, x < bound}.Finite := by
    refine ((List.finite_length_eq (Fin bound) size).image (List.map Fin.val)).subset ?_
    rintro t ⟨ht, hx⟩
    refine ⟨t.pmap Fin.mk hx, List.length_pmap.trans ht, ?_⟩
    rw [List.map_pmap]
    exact List.pmap_eq_self.mpr fun _ _ => rfl
  have hinput : {i : List Nat | i <:+ l}.Finite :=
    (List.finite_toSet l.tails).subset fun i hi => (List.mem_tails i l).mpr hi
  refine (((Set.finite_Iic size).prod (htape.prod hinput)).image
    fun t => (⟨t.1, t.2.1, t.2.2, []⟩ : RingState)).subset ?_
  rintro ⟨p, t, i, o⟩ ⟨h, ho⟩
  change o = [] at ho
  subst ho
  exact ⟨(p, t, i), ⟨h.ptr_le, ⟨h.length_eq, h.cell_lt⟩, h.suffix⟩, rfl⟩

end RingState

end LeanBF
