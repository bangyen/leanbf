/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Interpreter
import LeanBF.Theory.Ring.Decidable
import LeanBF.Theory.Ring.TwoCells.Bound

/-!
# Halting Is Decidable on Two Cells

One algorithm decides halting for every program and input on two cells, and with
three there is none (`ring_halting_decidable_iff`). In both cases the cells are
unbounded.

`two_cell_bound` bounds what a halting program writes. Put a `.` after every
command (`trace`), and what is written is everything a cell ever holds. So the
bound holds for the cells as well, all through the run. A run that goes above it
never halts, and one that stays below it has finitely many states, so it either
halts or repeats. The bound is computed from the program (`cost_le`), so the
algorithm does not depend on it.

## Main definitions

* `trace`: The program with a `.` after every command.

## Theorems

* `trace_cons`: Tracing a command.
* `trace_append`: Tracing goes part by part.
* `ring_trace`: The traced program writes everything the current cell holds.
* `fits_unbounded`: What a step keeps, if the current cell stays below a bound.
* `ring_halting_decidable_of_bound`: A bound on the output decides halting.
* `cost_trace`: Tracing at most doubles the cost.
* `cost_le`: The cost is bounded by a function of the program's number.
* `sizeOf_le_cost`: The size of a program is at most its cost.
* `grow_primrec`: `grow` is primitive recursive.
* `pow_encode_primrec`: So is the bound on the cost.
* `le_encode`: No entry of a list is above the list's number.
* `two_cells_halting_decidable`: Halting is decidable with two cells.
* `ring_halting_decidable_iff`: And with no more than two.
-/

namespace LeanBF

open RingState TwoCells

/-- The program with a `.` after every command. -/
def trace : Program → Program
  | [] => []
  | .loop b :: rest => .loop (trace b) :: trace rest
  | c :: rest => c :: .write :: trace rest

/-- Tracing a command. -/
theorem trace_cons {c : Instruction} (h : ∀ b, c ≠ .loop b) (rest : Program) :
    trace (c :: rest) = c :: .write :: trace rest := by
  cases c with
  | loop b => exact absurd rfl (h b)
  | inc_ptr | dec_ptr | inc_val | dec_val | read | write => rw [trace]; exact nofun

/-- Tracing goes part by part. -/
theorem trace_append (p q : Program) : trace (p ++ q) = trace p ++ trace q := by
  induction p using program_induct with
  | nil => rw [trace, List.nil_append, List.nil_append]
  | cmd c rest hc ih =>
      rw [List.cons_append, trace_cons hc, trace_cons hc, ih, List.cons_append, List.cons_append]
  | loop b rest _ ih => rw [List.cons_append, trace, trace, ih, List.cons_append]

/-- The traced program halts too, and writes everything the current cell holds
    from the first command on. -/
theorem ring_trace {c : Program × RingState} {t : RingState} (h : RingRunsTo .unbounded c t) :
    ∀ o : List Nat, ∃ o' : List Nat,
      RingRunsTo .unbounded (trace c.1, { c.2 with output := o }) { t with output := o' } ∧
      (∀ x ∈ o, x ∈ o') ∧
      ∀ k, ((advance .unbounded)^[k] c).2.cell = c.2.cell ∨
        ((advance .unbounded)^[k] c).2.cell ∈ o' := by
  induction h with
  | halt s =>
      refine fun o => ⟨o, by rw [trace]; exact .halt _, fun _ => id, fun k => .inl ?_⟩
      rw [Function.iterate_fixed (show advance .unbounded ([], s) = ([], s) from rfl) k]
  | step p s s' p' t hstep _ ih =>
      intro o
      have hadv : advance .unbounded (p, s) = (p', s') := by unfold advance; rw [hstep]; rfl
      -- Once the new value has been written, the rest of the run goes on from there.
      have hnext : ∀ o₁ : List Nat, (∀ x ∈ o, x ∈ o₁) → (s'.cell = s.cell ∨ s'.cell ∈ o₁) →
          (∀ u, RingRunsTo .unbounded (trace p', { s' with output := o₁ }) u →
            RingRunsTo .unbounded (trace p, { s with output := o }) u) →
          ∃ o' : List Nat,
            RingRunsTo .unbounded (trace p, { s with output := o }) { t with output := o' } ∧
            (∀ x ∈ o, x ∈ o') ∧
            ∀ k, ((advance .unbounded)^[k] (p, s)).2.cell = s.cell ∨
              ((advance .unbounded)^[k] (p, s)).2.cell ∈ o' := by
        intro o₁ ho hcell hrun
        rcases ih o₁ with ⟨o', h, hsub, hk⟩
        refine ⟨o', hrun _ h, fun x hx => hsub x (ho x hx), fun k => ?_⟩
        cases k with
        | zero => exact .inl rfl
        | succ k =>
            rw [Function.iterate_succ_apply, hadv]
            rcases hk k with h | h
            · rw [h]; exact hcell.imp id (hsub _)
            · exact .inr h
      rcases p with _ | ⟨i, rest⟩
      · cases hstep
      · cases i with
        | loop b =>
            change (if s.cell = 0 then _ else _) = _ at hstep
            by_cases h0 : s.cell = 0
            · rw [if_pos h0] at hstep
              cases hstep
              exact hnext o (fun _ => id) (.inl rfl) fun u hu => by
                rw [trace]; exact .step _ _ _ _ _ (if_pos h0) hu
            · rw [if_neg h0] at hstep
              cases hstep
              refine hnext o (fun _ => id) (.inl rfl) fun u hu => ?_
              rw [trace_append, trace_append, trace, trace] at hu
              rw [trace]
              exact .step _ _ _ _ _ (if_neg h0) hu
        | write =>
            cases hstep
            exact hnext (s.cell :: s.cell :: o) (fun _ hx => .tail _ (.tail _ hx)) (.inl rfl)
              fun u hu => by
                rw [trace_cons]
                · exact .step _ _ _ _ _ rfl (.step _ _ _ _ _ rfl hu)
                · exact nofun
        | inc_ptr | dec_ptr | inc_val | dec_val | read =>
            cases hstep
            exact hnext (_ :: o) (fun _ hx => .tail _ hx) (.inr List.mem_cons_self)
              fun u hu => by
                rw [trace_cons]
                · exact .step _ _ _ _ _ rfl (.step _ _ _ _ _ rfl hu)
                · exact nofun

/-- What a step keeps, if the current cell stays below a bound. -/
theorem fits_unbounded {bound size : Nat} {l : List Nat} {s s' : RingState} {p p' : Program}
    (h : s.Fits bound size l) (hstep : RingState.stepWith .unbounded p s = some (p', s'))
    (hcell : s'.cell < bound) : s'.Fits bound size l := by
  have hptr := h.ptr_le
  have hlen := h.length_eq
  have hset : ∀ v, (s.setCell v).cell < bound → (s.setCell v).Fits bound size l := fun v hv => by
    refine ⟨h.ptr_le, List.length_set.trans h.length_eq, fun x hx => ?_, h.suffix⟩
    by_cases hp : s.ptr < s.tape.length
    · have hv' : (s.setCell v).cell = v := by
        unfold cell setCell
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hp]
        rfl
      rw [hv'] at hv
      exact (List.mem_or_eq_of_mem_set hx).elim (h.cell_lt x) fun hxv => hxv ▸ hv
    · unfold setCell at hx
      dsimp only at hx
      rw [List.set_eq_of_length_le (Nat.le_of_not_lt hp)] at hx
      exact h.cell_lt x hx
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
  | .inc_val :: _ => cases hstep; exact hset _ hcell
  | .dec_val :: _ => cases hstep; exact hset _ hcell
  | .read :: _ =>
      cases hstep
      have hfits := hset _ hcell
      exact ⟨hfits.ptr_le, hfits.length_eq, hfits.cell_lt, (List.tail_suffix _).trans h.suffix⟩
  | .write :: _ => cases hstep; exact ⟨h.ptr_le, h.length_eq, h.cell_lt, h.suffix⟩
  | .loop _ :: _ =>
      change (if s.cell = 0 then _ else _) = _ at hstep
      split_ifs at hstep <;> cases hstep <;> exact h

/-- If a bound on what halting programs write can be computed from the program and
    the input, then halting is decidable. -/
theorem ring_halting_decidable_of_bound {size : Nat} {limit : Program → List Nat → Nat}
    (hlimit : Primrec₂ limit) (hbound : ∀ (B : Program) (l : List Nat) (t : RingState),
      RingRunsTo .unbounded (trace B, blank size l) t → ∀ x ∈ t.output, x ≤ limit B l) :
    ComputablePred fun c : Program × List Nat =>
      ∃ t, RingRunsTo .unbounded (c.1, blank size c.2) t := by
  -- A run that halts stays below the bound.
  have hbelow : ∀ (B : Program) (l : List Nat) (t : RingState),
      RingRunsTo .unbounded (B, blank size l) t → ∀ k,
        ((advance .unbounded)^[k] (B, blank size l)).2.cell < limit B l + 1 := by
    intro B l t h k
    rcases ring_trace h [] with ⟨o, htrace, _, hk⟩
    have h0 : (blank size l).cell = 0 := by
      unfold cell blank
      dsimp only
      cases size <;> rfl
    rcases hk k with h | h
    · rw [h, h0]; exact Nat.succ_pos _
    · exact Nat.lt_succ_of_le (hbound B l _ htrace _ h)
  have hstart : Primrec fun c : Program × List Nat => (c.1, blank size c.2) :=
    Primrec.fst.pair (blank_primrec.comp (Primrec.const size) Primrec.snd)
  have hrun : ∀ {f : (Program × List Nat) × Nat → Nat}, Primrec f →
      Primrec fun a : (Program × List Nat) × Nat =>
        (advance .unbounded)^[f a] (a.1.1, blank size a.1.2) := fun hf =>
    Primrec.nat_iterate hf (hstart.comp Primrec.fst)
      ((ring_advance_primrec isPrimrec_unbounded).comp Primrec.snd).to₂
  have herase : Primrec erase := Primrec.fst.pair
    (ring_mk_primrec (ring_ptr_primrec.comp Primrec.snd) (ring_tape_primrec.comp Primrec.snd)
      (ring_input_primrec.comp Primrec.snd) (Primrec.const []))
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨?_, ?_⟩
  · refine (rePred_exists (P := fun (c : Program × List Nat) k =>
      ((advance .unbounded)^[k] (c.1, blank size c.2)).1 = []) ?_).of_eq
      fun c => (exists_ringRunsTo_iff .unbounded _).symm
    exact Primrec.eq.comp (Primrec.fst.comp (hrun Primrec.snd)) (Primrec.const [])
  · -- Not halting: search for a repetition or for a cell above the bound.
    have hi : Primrec fun a : (Program × List Nat) × Nat => a.2.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have hd : Primrec fun a : (Program × List Nat) × Nat =>
        a.2.unpair.1 + (a.2.unpair.2 + 1) :=
      Primrec.nat_add.comp hi
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
    have hlin : Primrec fun a : (Program × List Nat) × Nat => limit a.1.1 a.1.2 + 1 :=
      Primrec.succ.comp (hlimit.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.fst))
    refine (rePred_exists (P := fun (c : Program × List Nat) k =>
      Repeats .unbounded (c.1, blank size c.2) k.unpair.1 k.unpair.2 ∨
        limit c.1 c.2 + 1 ≤
          ((advance .unbounded)^[k] (c.1, blank size c.2)).2.cell) ?_).of_eq
      fun ⟨B, l⟩ => ?_
    · exact PrimrecPred.or (PrimrecPred.and
        (Primrec.eq.comp (Primrec.fst.comp (hrun hi)) (Primrec.const [])).not
        (Primrec.eq.comp (herase.comp (hrun hi)) (herase.comp (hrun hd))))
        (Primrec.nat_le.comp hlin
          (ring_cell_primrec.comp (Primrec.snd.comp (hrun Primrec.snd))))
    · constructor
      · rintro ⟨k, hk | hk⟩ hhalt
        · rcases (exists_ringRunsTo_iff .unbounded _).mp hhalt with ⟨m, hm⟩
          exact not_halted_of_repeats hk m hm
        · rcases hhalt with ⟨t, ht⟩
          exact absurd (hbelow B l t ht k) (Nat.not_lt.mpr hk)
      · intro h
        by_cases hbig : ∃ k, limit B l + 1 ≤
            ((advance .unbounded)^[k] (B, blank size l)).2.cell
        · exact hbig.imp fun _ => .inr
        · have hsmall : ∀ k, ((advance .unbounded)^[k] (B, blank size l)).2.cell <
              limit B l + 1 := fun k => Nat.lt_of_not_le fun hk => hbig ⟨k, hk⟩
          have hfits : ∀ k, ((advance .unbounded)^[k] (B, blank size l)).2.Fits
              (limit B l + 1) size l := fun k => by
            induction k with
            | zero => exact fits_blank (Nat.succ_pos _) size l
            | succ k ih =>
                have hk := hsmall (k + 1)
                rw [Function.iterate_succ_apply'] at hk ⊢
                generalize (advance .unbounded)^[k] (B, blank size l) = c at ih hk ⊢
                unfold advance at hk ⊢
                cases hstep : RingState.stepWith .unbounded c.1 c.2 with
                | none => exact ih
                | some c' =>
                    rw [hstep] at hk
                    exact fits_unbounded ih hstep hk
          rcases repeats_of_fits
            (fun m hm => h ((exists_ringRunsTo_iff .unbounded _).mpr ⟨m, hm⟩)) hfits
            with ⟨i, d, hid⟩
          refine ⟨Nat.pair i d, .inl ?_⟩
          rw [Nat.unpair_pair]
          exact hid

/-- Tracing at most doubles the cost. -/
theorem cost_trace (B : Program) : cost (trace B) ≤ 2 * cost B := by
  induction B using program_induct with
  | nil => rw [trace, cost]; decide
  | cmd c rest hc ih =>
      rw [trace_cons hc, cost_cons hc, cost_cons (c := .write) nofun, cost_cons hc]
      omega
  | loop b rest hb ih => rw [trace, cost, cost]; omega

/-- The cost is bounded by a function of the program's number. -/
theorem cost_le (B : Program) : cost B ≤ 5 ^ Encodable.encode B := by
  induction B using program_induct with
  | nil => rw [cost]; exact Nat.one_le_pow _ _ (by decide)
  | cmd c rest hc ih =>
      rw [cost_cons hc, Encodable.encode_list_cons]
      have h1 : 1 ≤ 5 ^ Encodable.encode rest := Nat.one_le_pow _ _ (by decide)
      refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide)
        (Nat.succ_le_succ (Nat.right_le_pair (Encodable.encode c) (Encodable.encode rest))))
      rw [Nat.pow_succ]
      omega
  | loop b rest hb ih =>
      rw [cost, Encodable.encode_list_cons, encode_instr, encodeInstr, ← encode_prog]
      generalize Encodable.encode b = m at hb
      generalize Encodable.encode rest = k at ih
      have h1 : 1 ≤ 5 ^ m := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by decide)
      have h3 := Nat.le_mul_of_pos_right (5 ^ m) h2
      have h4 := Nat.le_mul_of_pos_left (5 ^ k) h1
      refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide)
        (Nat.succ_le_succ (Nat.add_le_pair (m + 6) k)))
      rw [show 5 ^ (m + 6 + k + 1) = 78125 * (5 ^ m * 5 ^ k) by ring]
      omega

/-- The size of a program is at most its cost. -/
theorem sizeOf_le_cost (B : Program) : sizeOf B ≤ cost B := by
  induction B using program_induct with
  | nil => rw [cost]; exact Nat.le_refl 1
  | cmd c rest hc ih =>
      have h1 : sizeOf c = 1 := by
        cases c with
        | loop b => exact absurd rfl (hc b)
        | inc_ptr | dec_ptr | inc_val | dec_val | read | write => rfl
      rw [cost_cons hc, List.cons.sizeOf_spec, h1]
      omega
  | loop b rest hb ih =>
      rw [cost, List.cons.sizeOf_spec, Instruction.loop.sizeOf_spec]
      omega

/-- `grow` is primitive recursive. -/
theorem grow_primrec : Primrec grow := by
  have hs : Primrec fun x : Nat => x + 1 := Primrec.succ
  refine (Primrec.nat_mul.comp (Primrec.const 100) (Primrec.nat_mul.comp hs
    (Primrec.nat_mul.comp hs (Primrec.nat_mul.comp hs (Primrec.nat_mul.comp hs hs))))).of_eq
    fun x => ?_
  unfold grow
  ring

/-- So is the bound on the cost. -/
theorem pow_encode_primrec : Primrec fun B : Program => 5 ^ Encodable.encode B := by
  refine (Primrec.nat_iterate Primrec.encode (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.const 5) Primrec.snd).to₂).of_eq fun B => ?_
  generalize Encodable.encode B = k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.pow_succ, Nat.mul_comm]

/-- No entry of a list is above the list's number. -/
theorem le_encode : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ Encodable.encode l
  | a :: l, x, h => by
      rw [Encodable.encode_list_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_succ_of_le (Nat.left_le_pair x _)
      · exact Nat.le_succ_of_le (Nat.le_trans (le_encode h) (Nat.right_le_pair _ _))

/-- One algorithm decides halting for every program and input with two unbounded
    cells. -/
theorem two_cells_halting_decidable :
    ComputablePred fun c : Program × List Nat =>
      ∃ t, RingRunsTo .unbounded (c.1, blank 2 c.2) t := by
  refine ring_halting_decidable_of_bound (limit := fun B l =>
    grow^[2 * 5 ^ Encodable.encode B * (l.length + 1)] 1 * (Encodable.encode l + 1)) ?_
    fun B l t h x hx => two_cell_bound (Nat.le_trans (cost_trace B)
      (Nat.mul_le_mul_left 2 (cost_le B))) (fun _ => le_encode) h x hx
  have hrounds : Primrec fun c : Program × List Nat =>
      2 * 5 ^ Encodable.encode c.1 * (c.2.length + 1) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (pow_encode_primrec.comp Primrec.fst))
      (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
  exact (Primrec.nat_mul.comp (Primrec.nat_iterate hrounds (Primrec.const 1)
    (grow_primrec.comp Primrec.snd).to₂)
    (Primrec.succ.comp (Primrec.encode.comp Primrec.snd))).to₂

/-- With unbounded cells, one algorithm decides whether a program halts on an input
    exactly when there are at most two cells. -/
theorem ring_halting_decidable_iff {size : Nat} (hsize : 1 ≤ size) :
    (ComputablePred fun c : Program × List Nat =>
      ∃ t, RingRunsTo .unbounded (c.1, blank size c.2) t) ↔ size ≤ 2 := by
  constructor
  · intro h
    rcases ring_halting_undecidable with ⟨B, hB⟩
    refine Nat.le_of_not_lt fun hlt => hB size hlt ?_
    rcases h with ⟨hdec, hcomp⟩
    exact ⟨fun n => hdec (B, [n]), hcomp.comp ((Computable.const B).pair
      (Primrec.list_cons.comp Primrec.id (Primrec.const [])).to_comp)⟩
  · intro h
    rcases (by omega : size = 1 ∨ size = 2) with rfl | rfl
    · refine ring_halting_decidable_of_bound
        (limit := fun B l => Encodable.encode l + 4 * 5 ^ Encodable.encode B) ?_
        fun B l t h x hx => ?_
      · exact (Primrec.nat_add.comp (Primrec.encode.comp Primrec.snd)
          (Primrec.nat_mul.comp (Primrec.const 4) (pow_encode_primrec.comp Primrec.fst))).to₂
      · have hle := one_cell_bound _ (fun _ => le_encode) h x hx
        have h1 := sizeOf_le_cost (trace B)
        have h2 := cost_trace B
        have h3 := cost_le B
        dsimp only
        omega
    · exact two_cells_halting_decidable

end LeanBF
