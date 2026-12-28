/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Ring.Finite
import LeanBF.Theory.Ring.Primrec
import LeanBF.Theory.Unary.Computes

/-!
# Halting Is Decidable on a Ring

With cells of bounded size on a ring, a run that never halts must repeat a
configuration, since only finitely many are reachable. A repetition can be
searched for, just as halting can, and exactly one of the two searches
succeeds. So one algorithm decides halting for every program, input and ring
size.

This is where the undecidability of `Theory.Unary` comes from: the same
language with the same cells has undecidable halting on an unbounded tape.

The output is left out when configurations are compared. It can grow for ever,
but no command reads it.

## Main definitions

* `RingState.erase`: A configuration without its output.
* `RingState.Repeats`: Two steps of a run agree, and it has not halted.

## Theorems

* `ring_iterate_halted`: A halted run stays where it is.
* `ringRunsTo_iff_iterate`: A run is some number of steps.
* `exists_ringRunsTo_iff`: Halting is spending the program in some number of
  steps.
* `erase_advance`: A step does not depend on the output.
* `erase_iterate_add`: Runs that agree go on agreeing.
* `not_halted_of_repeats`: A run that repeats never halts.
* `repeats_of_fits`: A run that never halts repeats, if it has finitely many states.
* `fits_blank`: A blank ring fits.
* `exists_repeats`: A run that never halts repeats.
* `rePred_exists`: Searching for a number that passes a test.
* `ring_halting_decidable`: Halting is decidable on a ring.
* `ring_halting_decidable_byte`: With 8-bit cells.
* `ring_halting_decidable_bit`: With one-bit cells.
* `boundedBy_byte`: A byte is below `256`.
* `boundedBy_bit`: A bit is below `2`.
-/

namespace LeanBF

namespace RingState

variable {cells : Cells}

/-- Once halted, a run stays where it is. -/
theorem ring_iterate_halted (cells : Cells) {m n : Nat} (hmn : m ≤ n)
    (c : Program × RingState) (h : ((advance cells)^[m] c).1 = []) :
    ((advance cells)^[n] c).1 = [] := by
  rcases Nat.exists_eq_add_of_le' hmn with ⟨k, rfl⟩
  rw [Function.iterate_add_apply]
  generalize (advance cells)^[m] c = d at h
  rcases d with ⟨p, s⟩
  change p = [] at h
  rw [h, Function.iterate_fixed (show advance cells ([], s) = ([], s) from rfl) k]

/-- A run ends in `t` exactly when some number of steps spends the program and
    leaves `t`. -/
theorem ringRunsTo_iff_iterate (cells : Cells) (c : Program × RingState) (t : RingState) :
    RingRunsTo cells c t ↔ ∃ n, (advance cells)^[n] c = ([], t) := by
  constructor
  · intro ht
    induction ht with
    | halt s => exact ⟨0, rfl⟩
    | step p s s' p' t hstep _ ih =>
        rcases ih with ⟨n, hn⟩
        refine ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        unfold advance at hn ⊢
        rwa [hstep]
  · rintro ⟨n, hn⟩
    induction n generalizing c with
    | zero =>
        change c = ([], t) at hn
        rw [hn]
        exact .halt t
    | succ n ih =>
        rcases c with ⟨p, s⟩
        rw [Function.iterate_succ_apply] at hn
        have ht := ih _ hn
        cases hstep : stepWith cells p s with
        | none =>
            unfold advance at ht
            rwa [hstep] at ht
        | some c' =>
            unfold advance at ht
            rw [hstep] at ht
            exact .step _ _ _ _ _ hstep ht

/-- A program halts exactly when some number of steps spends it. -/
theorem exists_ringRunsTo_iff (cells : Cells) (c : Program × RingState) :
    (∃ t, RingRunsTo cells c t) ↔ ∃ n, ((advance cells)^[n] c).1 = [] := by
  constructor
  · rintro ⟨t, ht⟩
    exact ((ringRunsTo_iff_iterate cells c t).mp ht).imp fun _ hn => congrArg Prod.fst hn
  · rintro ⟨n, hn⟩
    exact ⟨_, (ringRunsTo_iff_iterate cells c _).mpr ⟨n, Prod.ext hn rfl⟩⟩

/-- A configuration without its output. -/
def erase (c : Program × RingState) : Program × RingState := (c.1, { c.2 with output := [] })

/-- What a step does, apart from output, does not depend on the output. -/
theorem erase_advance (cells : Cells) (c : Program × RingState) :
    erase (advance cells (erase c)) = erase (advance cells c) := by
  rcases c with ⟨p, s⟩
  match p with
  | [] | .inc_ptr :: _ | .dec_ptr :: _ | .inc_val :: _ | .dec_val :: _ | .read :: _
  | .write :: _ => rfl
  | .loop body :: rest =>
      change erase ((if s.cell = 0 then _ else _ : Option _).getD _) =
        erase ((if s.cell = 0 then _ else _ : Option _).getD _)
      by_cases h : s.cell = 0
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; rfl

/-- Runs that agree, apart from output, go on agreeing. -/
theorem erase_iterate_add (cells : Cells) (c : Program × RingState) {a b : Nat}
    (h : erase ((advance cells)^[a] c) = erase ((advance cells)^[b] c)) :
    ∀ k, erase ((advance cells)^[a + k] c) = erase ((advance cells)^[b + k] c)
  | 0 => h
  | k + 1 => by
      rw [← Nat.add_assoc, ← Nat.add_assoc, Function.iterate_succ_apply',
        Function.iterate_succ_apply', ← erase_advance, erase_iterate_add cells c h k,
        erase_advance]

/-- After `i` steps the run has not halted, and `d + 1` steps later it is back
    where it was, apart from its output. -/
def Repeats (cells : Cells) (c : Program × RingState) (i d : Nat) : Prop :=
  ((advance cells)^[i] c).1 ≠ [] ∧
    erase ((advance cells)^[i] c) = erase ((advance cells)^[i + (d + 1)] c)

/-- A run that repeats never halts. -/
theorem not_halted_of_repeats {c : Program × RingState} {i d : Nat} (h : Repeats cells c i d)
    (n : Nat) : ((advance cells)^[n] c).1 ≠ [] := by
  -- Going round `n` times gets past any step at which it might have halted.
  have hround : ∀ k, erase ((advance cells)^[i] c) =
      erase ((advance cells)^[i + k * (d + 1)] c) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul, Nat.add_zero]
    | succ k ih =>
        have hnext := erase_iterate_add cells c h.2 (k * (d + 1))
        rw [show i + (d + 1) + k * (d + 1) = i + (k + 1) * (d + 1) by
          rw [Nat.succ_mul]; omega] at hnext
        exact ih.trans hnext
  intro hn
  have hle : n ≤ i + n * (d + 1) :=
    (Nat.le_mul_of_pos_right n (Nat.succ_pos d)).trans (Nat.le_add_left _ i)
  exact h.1 ((congrArg Prod.fst (hround n)).trans (ring_iterate_halted cells hle c hn))

/-- A run that never halts repeats, if all its states are among finitely many. -/
theorem repeats_of_fits {bound : Nat} {p : Program} {size : Nat} {l : List Nat}
    (h : ∀ n, ((advance cells)^[n] (p, blank size l)).1 ≠ [])
    (hfits : ∀ n, ((advance cells)^[n] (p, blank size l)).2.Fits bound size l) :
    ∃ i d, Repeats cells (p, blank size l) i d := by
  rcases exists_finite_codes p with ⟨S, hS, hp, hclosed⟩
  have hcode : ∀ n, ((advance cells)^[n] (p, blank size l)).1 ∈ S := by
    intro n
    induction n with
    | zero => exact hp
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        generalize (advance cells)^[n] (p, blank size l) = c at ih ⊢
        unfold advance
        cases hstep : stepWith cells c.1 c.2 with
        | none => exact ih
        | some c' => exact hclosed _ ih _ (codeStep_of_stepWith hstep)
  have hmem : ∀ n, erase ((advance cells)^[n] (p, blank size l)) ∈
      S ×ˢ {s : RingState | s.Fits bound size l ∧ s.output = []} := fun n =>
    ⟨hcode n, ⟨(hfits n).ptr_le, (hfits n).length_eq, (hfits n).cell_lt, (hfits n).suffix⟩, rfl⟩
  rcases (hS.prod (finite_fits bound size l)).exists_lt_map_eq_of_forall_mem hmem with
    ⟨i, j, hij, heq⟩
  refine ⟨i, j - i - 1, h i, ?_⟩
  rw [show i + (j - i - 1 + 1) = j by omega]
  exact heq

/-- A blank ring fits. -/
theorem fits_blank {bound : Nat} (hb : 0 < bound) (size : Nat) (l : List Nat) :
    (blank size l).Fits bound size l :=
  ⟨Nat.zero_le _, List.length_replicate, fun x hx => by
    rw [List.eq_of_mem_replicate hx]; exact hb, List.suffix_refl l⟩

/-- With bounded cells, a run that never halts repeats. -/
theorem exists_repeats {bound : Nat} (hc : cells.BoundedBy bound) (p : Program) (size : Nat)
    (l : List Nat) (h : ∀ n, ((advance cells)^[n] (p, blank size l)).1 ≠ []) :
    ∃ i d, Repeats cells (p, blank size l) i d := by
  refine repeats_of_fits (bound := bound) h fun n => ?_
  induction n with
  | zero => exact fits_blank hc.pos size l
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize (advance cells)^[n] (p, blank size l) = c at ih ⊢
      unfold advance
      cases hstep : stepWith cells c.1 c.2 with
      | none => exact ih
      | some c' => exact fits_stepWith hc ih hstep

/-- Whether some number passes a primitive recursive test can be searched
    for. -/
theorem rePred_exists {α : Type} [Primcodable α] {P : α → Nat → Prop}
    (h : PrimrecRel P) : REPred fun a => ∃ n, P a n := by
  classical
  have hsearch : Partrec fun a : α =>
      Nat.rfindOpt fun n => if P a n then some () else none :=
    Partrec.rfindOpt
      (Primrec.ite h (Primrec.const (some ())) (Primrec.const none)).to₂.to_comp
  refine (Partrec.dom_re hsearch).of_eq fun a => Nat.rfindOpt_dom.trans ?_
  constructor
  · rintro ⟨n, x, hx⟩
    by_cases hP : P a n
    · exact ⟨n, hP⟩
    · rw [if_neg hP] at hx
      cases hx
  · rintro ⟨n, hn⟩
    exact ⟨n, (), if_pos hn⟩

end RingState

open RingState

/-- Halting is decidable on a ring of cells of bounded size: one algorithm
    takes a program, an input and the number of cells, and decides whether the
    program halts. -/
theorem ring_halting_decidable {cells : Cells} {bound : Nat} (hp : cells.IsPrimrec)
    (hc : cells.BoundedBy bound) :
    ComputablePred fun c : Program × List Nat × Nat =>
      ∃ t, RingRunsTo cells (c.1, RingState.blank c.2.2 c.2.1) t := by
  have hstart : Primrec fun c : Program × List Nat × Nat =>
      (c.1, RingState.blank c.2.2 c.2.1) :=
    Primrec.fst.pair (blank_primrec.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd))
  have hrun : ∀ {f : (Program × List Nat × Nat) × Nat → Nat}, Primrec f →
      Primrec fun a : (Program × List Nat × Nat) × Nat =>
        (advance cells)^[f a] (a.1.1, RingState.blank a.1.2.2 a.1.2.1) := fun hf =>
    Primrec.nat_iterate hf (hstart.comp Primrec.fst)
      ((ring_advance_primrec hp).comp Primrec.snd).to₂
  have herase : Primrec erase := Primrec.fst.pair
    (ring_mk_primrec (ring_ptr_primrec.comp Primrec.snd) (ring_tape_primrec.comp Primrec.snd)
      (ring_input_primrec.comp Primrec.snd) (Primrec.const []))
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨?_, ?_⟩
  · -- Halting: search for the number of steps.
    refine (rePred_exists (P := fun (c : Program × List Nat × Nat) n =>
      ((advance cells)^[n] (c.1, RingState.blank c.2.2 c.2.1)).1 = []) ?_).of_eq
      fun c => (exists_ringRunsTo_iff cells _).symm
    exact Primrec.eq.comp (Primrec.fst.comp (hrun Primrec.snd)) (Primrec.const [])
  · -- Not halting: search for a repetition, given as a pair of numbers.
    have hi : Primrec fun a : (Program × List Nat × Nat) × Nat => a.2.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have hd : Primrec fun a : (Program × List Nat × Nat) × Nat =>
        a.2.unpair.1 + (a.2.unpair.2 + 1) :=
      Primrec.nat_add.comp hi
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
    refine (rePred_exists (P := fun (c : Program × List Nat × Nat) n =>
      Repeats cells (c.1, RingState.blank c.2.2 c.2.1) n.unpair.1 n.unpair.2) ?_).of_eq
      fun c => ?_
    · exact PrimrecPred.and
        (Primrec.eq.comp (Primrec.fst.comp (hrun hi)) (Primrec.const [])).not
        (Primrec.eq.comp (herase.comp (hrun hi)) (herase.comp (hrun hd)))
    · rw [exists_ringRunsTo_iff, not_exists]
      constructor
      · rintro ⟨n, hn⟩
        exact not_halted_of_repeats hn
      · intro h
        rcases exists_repeats hc c.1 c.2.2 c.2.1 h with ⟨i, d, hid⟩
        refine ⟨Nat.pair i d, ?_⟩
        rw [Nat.unpair_pair]
        exact hid

/-- A byte is below `256`. -/
theorem boundedBy_byte : Cells.byte.BoundedBy 256 :=
  ⟨by omega, fun _ _ => Nat.mod_lt _ (by omega), fun _ _ => Nat.mod_lt _ (by omega),
    fun _ => Nat.mod_lt _ (by omega)⟩

/-- A bit is below `2`. -/
theorem boundedBy_bit : Cells.bit.BoundedBy 2 :=
  ⟨by omega, fun _ _ => Nat.mod_lt _ (by omega), fun _ _ => Nat.mod_lt _ (by omega),
    fun _ => Nat.mod_lt _ (by omega)⟩

/-- Halting is decidable with 8-bit cells on a ring of any given size. -/
theorem ring_halting_decidable_byte :
    ComputablePred fun c : Program × List Nat × Nat =>
      ∃ t, RingRunsTo .byte (c.1, RingState.blank c.2.2 c.2.1) t :=
  ring_halting_decidable isPrimrec_byte boundedBy_byte

/-- Halting is decidable with one-bit cells on a ring of any given size. -/
theorem ring_halting_decidable_bit :
    ComputablePred fun c : Program × List Nat × Nat =>
      ∃ t, RingRunsTo .bit (c.1, RingState.blank c.2.2 c.2.1) t :=
  ring_halting_decidable isPrimrec_bit boundedBy_bit

end LeanBF
