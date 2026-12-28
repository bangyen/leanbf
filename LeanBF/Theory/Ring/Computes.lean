/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Computability
import LeanBF.Theory.Ring.Balanced
import LeanBF.Theory.ThreeCells

/-!
# What a Ring of Unbounded Cells Computes

`Theory.Ring.Balanced` shows that programs which always return the pointer do
the same on a ring as on the unbounded tape, and `Packed.packed_computes`
that such programs, with three cells, compute every partial recursive function.
So a ring of three cells that each hold any number computes exactly the partial
recursive functions (`partrec_iff_ring`), and its halting is undecidable
(`ring_halting_undecidable`).

`Theory.Ring.Decidable` has the other side: with a bound on what a cell holds,
halting is decidable for every number of cells.

## Main definitions

* `evalRing`: What a program outputs on a ring, if it halts.
* `RingComputesFun`: A program computes a function on a ring of some size.

## Theorems

* `ringRunsTo_unique`: A program has one result on a ring.
* `mem_evalRing_iff`: `evalRing` returns the outputs of halting runs.
* `evalRing_partrec`: One `Partrec` function runs every program on every ring.
* `ring_computes`: Three unbounded cells compute every partial recursive function.
* `partrec_iff_ring`: And nothing else, on a ring of any size from three up.
* `ring_halting_undecidable`: Halting is undecidable with three unbounded cells.
-/

namespace LeanBF

open RingState

/-- A program has at most one result on a ring. -/
theorem ringRunsTo_unique {cells : Cells} {c : Program × RingState} {t u : RingState}
    (ht : RingRunsTo cells c t) (hu : RingRunsTo cells c u) : t = u := by
  rcases (ringRunsTo_iff_iterate cells c t).mp ht with ⟨n, hn⟩
  rcases (ringRunsTo_iff_iterate cells c u).mp hu with ⟨m, hm⟩
  have hfix : ∀ (s : RingState) k, (advance cells)^[k] ([], s) = ([], s) := fun s =>
    Function.iterate_fixed rfl
  -- After `n + m` steps both runs are over.
  have h : (([], t) : Program × RingState) = ([], u) := by
    rw [← hfix t m, ← hn, ← hfix u n, ← hm, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply, Nat.add_comm]
  exact congrArg Prod.snd h

/-- What a program outputs on a blank ring of the given size, latest first;
    undefined if it does not halt. -/
def evalRing (cells : Cells) (p : Program) (c : Nat × List Nat) : Part (List Nat) :=
  Nat.rfindOpt fun n =>
    if ((advance cells)^[n] (p, blank c.1 c.2)).1 = [] then
      some ((advance cells)^[n] (p, blank c.1 c.2)).2.output else none

/-- `evalRing` returns exactly the outputs of halting runs. -/
theorem mem_evalRing_iff (cells : Cells) (p : Program) (c : Nat × List Nat) (out : List Nat) :
    out ∈ evalRing cells p c ↔
      ∃ t, RingRunsTo cells (p, blank c.1 c.2) t ∧ t.output = out := by
  have hsound : ∀ o ∈ evalRing cells p c,
      ∃ t, RingRunsTo cells (p, blank c.1 c.2) t ∧ t.output = o := by
    intro o ho
    rcases Nat.rfindOpt_spec ho with ⟨n, hn⟩
    by_cases h : ((advance cells)^[n] (p, blank c.1 c.2)).1 = []
    · rw [if_pos h] at hn
      exact ⟨_, (ringRunsTo_iff_iterate cells _ _).mpr ⟨n, Prod.ext h rfl⟩, Option.some.inj hn⟩
    · rw [if_neg h] at hn
      cases hn
  refine ⟨hsound out, ?_⟩
  rintro ⟨t, ht, hout⟩
  rcases (ringRunsTo_iff_iterate cells _ t).mp ht with ⟨n, hn⟩
  have hdom : (evalRing cells p c).Dom :=
    Nat.rfindOpt_dom.mpr ⟨n, _, if_pos (congrArg Prod.fst hn)⟩
  rcases Part.dom_iff_mem.mp hdom with ⟨o, ho⟩
  rcases hsound o ho with ⟨t', ht', hout'⟩
  rw [ringRunsTo_unique ht' ht, hout] at hout'
  rw [hout']
  exact ho

/-- One `Partrec` function runs every program on every ring and input. -/
theorem evalRing_partrec {cells : Cells} (h : cells.IsPrimrec) : Partrec₂ (evalRing cells) := by
  have hrun : Primrec fun a : (Program × (Nat × List Nat)) × Nat =>
      (advance cells)^[a.2] (a.1.1, blank a.1.2.1 a.1.2.2) :=
    Primrec.nat_iterate Primrec.snd ((Primrec.fst.comp Primrec.fst).pair
      (blank_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      ((ring_advance_primrec h).comp Primrec.snd)
  exact Partrec.rfindOpt (Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp hrun) (Primrec.const []))
    (Primrec.option_some.comp (ring_output_primrec.comp (Primrec.snd.comp hrun)))
    (Primrec.const none)).to₂.to_comp

/-- The program `B` computes `f` on a ring of `size` cells that each hold any
    number: from a blank ring with `n` as its only input, it halts exactly
    when `f n` is defined, and outputs `[x]` exactly when `f n` is `x`. -/
def RingComputesFun (size : Nat) (B : Program) (f : Nat →. Nat) : Prop :=
  ∀ n : Nat,
    ((∃ t, RingRunsTo .unbounded (B, blank size [n]) t) ↔ (f n).Dom) ∧
    ∀ x, (∃ t, RingRunsTo .unbounded (B, blank size [n]) t ∧ t.output = [x]) ↔ x ∈ f n

/-- For every `Nat.Partrec` function one program computes it on every ring of
    three cells or more. -/
theorem ring_computes {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ B : Program, ∀ size ≥ 3, RingComputesFun size B f := by
  rcases Packed.packed_computes hf with ⟨B, hframe, hB⟩
  have hhalts : ∀ {size : Nat}, 3 ≤ size → ∀ n,
      (∃ t, RingRunsTo .unbounded (B, blank size [n]) t) ↔ (f n).Dom := fun hsize n => by
    rw [← ring_halts_of_frame (W := 2) hframe hsize, ← (hB n).1]
    exact exists_congr fun t => runsToWith_unbounded_iff _ _
  refine ⟨B, fun size hsize n => ⟨hhalts hsize n, fun x => ?_⟩⟩
  rw [← ring_agrees_of_frame (W := 2) hframe hsize]
  refine (exists_congr fun t => and_congr_left' (runsToWith_unbounded_iff _ _)).trans
    ⟨fun ⟨t, ht, hout⟩ => ?_, (hB n).2 x⟩
  -- The run is unique, so what it wrote is the value.
  rcases Part.dom_iff_mem.mp ((hB n).1.mp ⟨t, ht⟩) with ⟨y, hy⟩
  rcases (hB n).2 y hy with ⟨u, hu, huout⟩
  rw [runsTo_deterministic _ _ _ ht hu, huout] at hout
  rw [← List.singleton_inj.mp hout]
  exact hy

/-- A ring of three cells or more, each holding any number, computes exactly the
    `Nat.Partrec` functions. -/
theorem partrec_iff_ring {size : Nat} (hsize : 3 ≤ size) (f : Nat →. Nat) :
    Nat.Partrec f ↔ ∃ B : Program, RingComputesFun size B f := by
  refine ⟨fun hf => (ring_computes hf).imp fun _ h => h size hsize, fun ⟨B, hB⟩ => ?_⟩
  have hinput : Computable fun n : Nat => (size, [n]) :=
    ((Primrec.const size).pair
      (Primrec.list_cons.comp Primrec.id (Primrec.const []))).to_comp
  have heval : Partrec fun n : Nat => evalRing .unbounded B (size, [n]) :=
    (evalRing_partrec isPrimrec_unbounded).comp (Computable.const B) hinput
  have hval : Partrec₂ fun (_ : Nat) (out : List Nat) => (singletonVal out : Part Nat) :=
    (singletonVal_primrec.to_comp.comp Computable.snd).ofOption
  refine Partrec.nat_iff.mp ((heval.bind hval).of_eq fun n => Part.ext fun x => ?_)
  rw [← (hB n).2 x, Part.mem_bind_iff]
  constructor
  · rintro ⟨out, hout, hx⟩
    rw [← (singletonVal_eq_some_iff out x).mp (Part.mem_ofOption.mp hx)]
    exact (mem_evalRing_iff _ _ _ _).mp hout
  · exact fun hout => ⟨[x], (mem_evalRing_iff _ _ _ _).mpr hout,
      Part.mem_ofOption.mpr ((singletonVal_eq_some_iff [x] x).mpr rfl)⟩

/-- Halting is undecidable with as few as three cells, if each holds any number:
    for one fixed program, no algorithm decides from its input whether it
    halts. -/
theorem ring_halting_undecidable :
    ∃ B : Program, ∀ size ≥ 3, ¬ ComputablePred fun n : Nat =>
      ∃ t, RingRunsTo .unbounded (B, blank size [n]) t := by
  rcases ring_computes Register.partrec_evalPacked with ⟨B, hB⟩
  refine ⟨B, fun size hsize h => halting_problem_nat 0 ?_⟩
  have hpair : Computable fun c : Nat => Nat.pair c 0 :=
    (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)).to_comp
  rcases h with ⟨hdec, hcomp⟩
  refine ComputablePred.of_eq ⟨fun c => hdec (Nat.pair c 0), hcomp.comp hpair⟩ fun c => ?_
  have hc := (hB size hsize (Nat.pair c 0)).1
  simpa only [Nat.unpair_pair] using hc

end LeanBF
