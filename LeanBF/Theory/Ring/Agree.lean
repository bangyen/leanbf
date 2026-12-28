/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Ring.Decidable
import Mathlib.Data.Int.ModEq

/-!
# The Ring and the Unbounded Tape Agree

A ring of cells differs from the unbounded tape only when a program goes all
the way round it. If the pointer stays within `size` consecutive cells, the
two machines take the same steps, so one halts exactly when the other does,
with the same output (`ring_agrees`). The cells can be any `size` in a row:
going left of the starting cell is no different.

A program that halts has only visited finitely many cells, so every halting
run on the unbounded tape is also the run on any large enough ring
(`ring_of_runsToWith`). The converse fails: `+[>+]` halts on a ring of bits by
coming round to where it started.

## Main definitions

* `tapeAdvance`: One step on the unbounded tape, standing still once halted.
* `StaysWithin`: The pointer never leaves a row of cells.
* `Agrees`: A ring holds the same state as part of the unbounded tape.

## Theorems

* `tapeAdvance_loop`: One step of a loop.
* `runsToWith_iff_iterate`: A run is some number of steps.
* `emod_add_one`: The position on a ring after moving right.
* `emod_sub_one`: The position on a ring after moving left.
* `eq_of_emod_eq`: Cells in a row of `size` have different positions.
* `agrees_cell`: The current cells agree.
* `agrees_setCell`: Overwriting the current cell keeps the states agreeing.
* `agrees_advance`: So does a step.
* `agrees_blank`: The starting states agree.
* `agrees_iterate`: Agreement lasts as long as the pointer stays in the row.
* `ring_agrees`: The two machines halt alike, with the same output.
* `ptr_iterate_le`: The pointer moves at most one cell a step.
* `ring_of_runsToWith`: Halting runs are the same on every large enough ring.
-/

namespace LeanBF

namespace RingState

/-- One step on the unbounded tape, leaving a halted configuration where it
    is. -/
def tapeAdvance (cells : Cells) (c : Program × State) : Program × State :=
  (LeanBF.stepWith cells c.1 c.2).getD c

/-- One step of a loop on the unbounded tape. -/
theorem tapeAdvance_loop (cells : Cells) (body rest : Program) (s : State) :
    tapeAdvance cells (.loop body :: rest, s) =
      if s.currentVal = 0 then (rest, s) else (body ++ [.loop body] ++ rest, s) := by
  change Option.getD (if s.currentVal = 0 then some (rest, s)
    else some (body ++ [.loop body] ++ rest, s)) _ = _
  by_cases h : s.currentVal = 0
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- A run on the unbounded tape ends in `t` exactly when some number of steps
    spends the program and leaves `t`. -/
theorem runsToWith_iff_iterate (cells : Cells) (c : Program × State) (t : State) :
    RunsToWith cells c t ↔ ∃ n, (tapeAdvance cells)^[n] c = ([], t) := by
  constructor
  · intro ht
    induction ht with
    | halt s => exact ⟨0, rfl⟩
    | step p s s' p' t hstep _ ih =>
        rcases ih with ⟨n, hn⟩
        refine ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        unfold tapeAdvance at hn ⊢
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
        cases hstep : LeanBF.stepWith cells p s with
        | none =>
            unfold tapeAdvance at ht
            rwa [hstep] at ht
        | some c' =>
            unfold tapeAdvance at ht
            rw [hstep] at ht
            exact .step _ _ _ _ _ hstep ht

/-- The pointer never leaves the `size` cells from `lo` on. -/
def StaysWithin (cells : Cells) (lo : Int) (size : Nat) (c : Program × State) : Prop :=
  ∀ n, lo ≤ ((tapeAdvance cells)^[n] c).2.ptr ∧ ((tapeAdvance cells)^[n] c).2.ptr < lo + size

/-- The ring `r` holds what the unbounded tape of `s` does in the `size` cells
    from `lo` on, each cell at its position modulo `size`. -/
structure Agrees (lo : Int) (size : Nat) (s : State) (r : RingState) : Prop where
  /-- The pointers are at the same cell. -/
  ptr_eq : (r.ptr : Int) = s.ptr % size
  /-- The ring has `size` cells. -/
  length_eq : r.tape.length = size
  /-- The cells hold the same values. -/
  cell_eq : ∀ j, lo ≤ j → j < lo + size → r.tape.getD (j % size).toNat 0 = s.tape j
  /-- The same input is left. -/
  input_eq : r.input = s.input
  /-- The same output has been written. -/
  output_eq : r.output = s.output

/-- The position on a ring after moving right. -/
theorem emod_add_one {n : Int} (hn : 0 < n) (a : Int) :
    (a + 1) % n = if a % n + 1 < n then a % n + 1 else 0 := by
  have h0 := Int.emod_nonneg a (Int.ne_of_gt hn)
  have h1 := Int.emod_lt_of_pos a hn
  rw [← Int.emod_add_emod]
  by_cases h : a % n + 1 < n
  · rw [if_pos h, Int.emod_eq_of_lt (by omega) h]
  · rw [if_neg h, show a % n + 1 = n by omega, Int.emod_self]

/-- The position on a ring after moving left. -/
theorem emod_sub_one {n : Int} (hn : 0 < n) (a : Int) :
    (a - 1) % n = if a % n = 0 then n - 1 else a % n - 1 := by
  have h0 := Int.emod_nonneg a (Int.ne_of_gt hn)
  have h1 := Int.emod_lt_of_pos a hn
  rw [Int.sub_eq_add_neg, ← Int.emod_add_emod]
  by_cases h : a % n = 0
  · rw [if_pos h, h, ← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [if_neg h, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- Cells in a row no longer than the ring have different positions on it. -/
theorem eq_of_emod_eq {n lo a b : Int} (ha : lo ≤ a) (ha' : a < lo + n) (hb : lo ≤ b)
    (hb' : b < lo + n) (h : a % n = b % n) : a = b := by
  have hdvd : n ∣ b - a := Int.ModEq.dvd h
  have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

variable {cells : Cells} {lo : Int} {size : Nat} {s : State} {r : RingState}

/-- The current cells agree. -/
theorem agrees_cell (h : Agrees lo size s r) (hlo : lo ≤ s.ptr) (hhi : s.ptr < lo + size) :
    r.cell = s.currentVal := by
  have hcell := h.cell_eq s.ptr hlo hhi
  rwa [← h.ptr_eq, Int.toNat_natCast] at hcell

/-- Overwriting the current cell on both keeps them agreeing. -/
theorem agrees_setCell (h : Agrees lo size s r) (hlo : lo ≤ s.ptr) (hhi : s.ptr < lo + size)
    (v : Nat) :
    Agrees lo size { s with tape := fun i => if i = s.ptr then v else s.tape i }
      (r.setCell v) where
  ptr_eq := h.ptr_eq
  length_eq := List.length_set.trans h.length_eq
  cell_eq j hj hj' := by
    have hpos : (0 : Int) < size := by omega
    have hptr := h.ptr_eq
    have h0 := Int.emod_nonneg j (Int.ne_of_gt hpos)
    have hlt := Int.emod_lt_of_pos s.ptr hpos
    have hlen := h.length_eq
    change (r.tape.set r.ptr v).getD (j % size).toNat 0 = if j = s.ptr then v else s.tape j
    rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hjp : j = s.ptr
    · rw [if_pos (by rw [hjp]; omega), if_pos (by omega), if_pos hjp, Option.getD_some]
    · have hne : r.ptr ≠ (j % size).toNat := fun he =>
        hjp (eq_of_emod_eq hj hj' hlo hhi (by omega))
      rw [if_neg hne, if_neg hjp, ← List.getD_eq_getElem?_getD]
      exact h.cell_eq j hj hj'
  input_eq := h.input_eq
  output_eq := h.output_eq

/-- States that agree take the same step, and agree after it. -/
theorem agrees_advance (h : Agrees lo size s r) (hlo : lo ≤ s.ptr) (hhi : s.ptr < lo + size)
    (p : Program) :
    (tapeAdvance cells (p, s)).1 = (advance cells (p, r)).1 ∧
      Agrees lo size (tapeAdvance cells (p, s)).2 (advance cells (p, r)).2 := by
  have hcell := agrees_cell h hlo hhi
  have hpos : (0 : Int) < size := by omega
  have hptr := h.ptr_eq
  have hlen := h.length_eq
  match p with
  | [] => exact ⟨rfl, h⟩
  | .inc_ptr :: _ =>
      refine ⟨rfl, ?_, h.length_eq, h.cell_eq, h.input_eq, h.output_eq⟩
      change ((if r.ptr + 1 < r.tape.length then r.ptr + 1 else 0 : Nat) : Int) =
        (s.ptr + 1) % size
      rw [emod_add_one hpos, ← hptr, hlen]
      split_ifs <;> omega
  | .dec_ptr :: _ =>
      refine ⟨rfl, ?_, h.length_eq, h.cell_eq, h.input_eq, h.output_eq⟩
      change ((if r.ptr = 0 then r.tape.length - 1 else r.ptr - 1 : Nat) : Int) =
        (s.ptr - 1) % size
      rw [emod_sub_one hpos, ← hptr, hlen]
      split_ifs <;> omega
  | .inc_val :: rest | .dec_val :: rest =>
      refine ⟨rfl, ?_⟩
      have hmod : ∀ f : Nat → Nat, s.modifyCell f =
          { s with tape := fun i => if i = s.ptr then f s.currentVal else s.tape i } := by
        intro f
        refine State.ext rfl (funext fun j => ?_) rfl rfl
        change (if j = s.ptr then f (s.tape j) else s.tape j) = if j = s.ptr then _ else _
        by_cases hj : j = s.ptr
        · rw [if_pos hj, if_pos hj, hj]; rfl
        · rw [if_neg hj, if_neg hj]
      first
        | change Agrees lo size (s.modifyCell cells.incr) (r.setCell (cells.incr r.cell))
        | change Agrees lo size (s.modifyCell cells.decr) (r.setCell (cells.decr r.cell))
      rw [hmod, hcell]
      exact agrees_setCell h hlo hhi _
  | .read :: _ =>
      refine ⟨rfl, ?_⟩
      have hset := agrees_setCell h hlo hhi (cells.store (s.input.headD 0))
      refine ⟨hset.ptr_eq, ?_, ?_, congrArg List.tail h.input_eq, h.output_eq⟩
      · exact List.length_set.trans h.length_eq
      · intro j hj hj'
        change (r.setCell (cells.store (r.input.headD 0))).tape.getD _ 0 = _
        rw [h.input_eq]
        exact hset.cell_eq j hj hj'
  | .write :: _ =>
      exact ⟨rfl, h.ptr_eq, h.length_eq, h.cell_eq, h.input_eq,
        congrArg₂ List.cons hcell h.output_eq⟩
  | .loop body :: rest =>
      have hring : advance cells (.loop body :: rest, r) =
          if r.cell = 0 then (rest, r) else (body ++ [.loop body] ++ rest, r) := by
        change Option.getD (if r.cell = 0 then some (rest, r)
          else some (body ++ [.loop body] ++ rest, r)) _ = _
        by_cases h0 : r.cell = 0
        · rw [if_pos h0, if_pos h0]; rfl
        · rw [if_neg h0, if_neg h0]; rfl
      rw [tapeAdvance_loop, hring, hcell]
      by_cases h0 : s.currentVal = 0
      · rw [if_pos h0, if_pos h0]; exact ⟨rfl, h⟩
      · rw [if_neg h0, if_neg h0]; exact ⟨rfl, h⟩

/-- A blank ring agrees with the blank tape, wherever the row is. -/
theorem agrees_blank (lo : Int) (size : Nat) (l : List Nat) :
    Agrees lo size { State.mkEmpty with input := l } (blank size l) where
  ptr_eq := (Int.zero_emod _).symm
  length_eq := List.length_replicate
  cell_eq j _ _ := by
    change (List.replicate size 0).getD _ 0 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl
  input_eq := rfl
  output_eq := rfl

/-- States that agree go on agreeing while the pointer stays in the row. -/
theorem agrees_iterate {p : Program} (h : Agrees lo size s r)
    (hstay : StaysWithin cells lo size (p, s)) : ∀ n,
    ((tapeAdvance cells)^[n] (p, s)).1 = ((advance cells)^[n] (p, r)).1 ∧
      Agrees lo size ((tapeAdvance cells)^[n] (p, s)).2 ((advance cells)^[n] (p, r)).2
  | 0 => ⟨rfl, h⟩
  | n + 1 => by
      rcases agrees_iterate h hstay n with ⟨hp, ha⟩
      have hw := hstay n
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      generalize (tapeAdvance cells)^[n] (p, s) = c at hp ha hw ⊢
      generalize (advance cells)^[n] (p, r) = d at hp ha ⊢
      rcases c with ⟨q, u⟩
      rcases d with ⟨q', v⟩
      cases hp
      exact agrees_advance ha hw.1 hw.2 q

/-- A program whose pointer stays within `size` consecutive cells of the
    unbounded tape does the same on a ring of `size` cells: it halts on one
    exactly when it halts on the other, with the same output. -/
theorem ring_agrees {p : Program} {l : List Nat}
    (hstay : StaysWithin cells lo size (p, { State.mkEmpty with input := l }))
    (out : List Nat) :
    (∃ t, RunsToWith cells (p, { State.mkEmpty with input := l }) t ∧ t.output = out) ↔
      ∃ t, RingRunsTo cells (p, blank size l) t ∧ t.output = out := by
  have hall := agrees_iterate (agrees_blank lo size l) hstay
  constructor
  · rintro ⟨t, ht, hout⟩
    rcases (runsToWith_iff_iterate cells _ t).mp ht with ⟨n, hn⟩
    rcases hall n with ⟨hp, ha⟩
    rw [hn] at hp ha
    exact ⟨_, (ringRunsTo_iff_iterate cells _ _).mpr ⟨n, Prod.ext hp.symm rfl⟩,
      ha.output_eq.trans hout⟩
  · rintro ⟨t, ht, hout⟩
    rcases (ringRunsTo_iff_iterate cells _ t).mp ht with ⟨n, hn⟩
    rcases hall n with ⟨hp, ha⟩
    rw [hn] at hp ha
    exact ⟨_, (runsToWith_iff_iterate cells _ _).mpr ⟨n, Prod.ext hp rfl⟩,
      ha.output_eq.symm.trans hout⟩

/-- The pointer moves at most one cell a step. -/
theorem ptr_iterate_le (cells : Cells) (c : Program × State) : ∀ n : Nat,
    c.2.ptr - n ≤ ((tapeAdvance cells)^[n] c).2.ptr ∧
      ((tapeAdvance cells)^[n] c).2.ptr ≤ c.2.ptr + n
  | 0 => ⟨by change c.2.ptr - ((0 : Nat) : Int) ≤ c.2.ptr; omega,
      by change c.2.ptr ≤ c.2.ptr + ((0 : Nat) : Int); omega⟩
  | n + 1 => by
      have ih := ptr_iterate_le cells c n
      have hstep : ∀ d : Program × State, d.2.ptr - 1 ≤ (tapeAdvance cells d).2.ptr ∧
          (tapeAdvance cells d).2.ptr ≤ d.2.ptr + 1 := by
        rintro ⟨q, u⟩
        match q with
        | [] | .inc_val :: _ | .dec_val :: _ | .read :: _ | .write :: _ =>
            change u.ptr - 1 ≤ u.ptr ∧ u.ptr ≤ u.ptr + 1
            omega
        | .inc_ptr :: _ =>
            change u.ptr - 1 ≤ u.ptr + 1 ∧ u.ptr + 1 ≤ u.ptr + 1
            omega
        | .dec_ptr :: _ =>
            change u.ptr - 1 ≤ u.ptr - 1 ∧ u.ptr - 1 ≤ u.ptr + 1
            omega
        | .loop body :: rest =>
            rw [tapeAdvance_loop]
            by_cases h0 : u.currentVal = 0
            · rw [if_pos h0]
              change u.ptr - 1 ≤ u.ptr ∧ u.ptr ≤ u.ptr + 1
              omega
            · rw [if_neg h0]
              change u.ptr - 1 ≤ u.ptr ∧ u.ptr ≤ u.ptr + 1
              omega
      have hlast := hstep ((tapeAdvance cells)^[n] c)
      rw [Function.iterate_succ_apply']
      omega

/-- Every halting run on the unbounded tape is also the run on any large
    enough ring, with the same output. -/
theorem ring_of_runsToWith {p : Program} {l : List Nat} {t : State}
    (h : RunsToWith cells (p, { State.mkEmpty with input := l }) t) :
    ∃ least, ∀ size ≥ least, ∃ r, RingRunsTo cells (p, blank size l) r ∧
      r.output = t.output := by
  rcases (runsToWith_iff_iterate cells _ t).mp h with ⟨n, hn⟩
  refine ⟨2 * n + 1, fun size hsize => (ring_agrees (lo := -n) ?_ t.output).mp ⟨t, h, rfl⟩⟩
  intro k
  -- The pointer moves for at most `n` steps, so it stays within `n` of cell `0`.
  have hbound : ∀ k ≤ n, -(n : Int) ≤ ((tapeAdvance cells)^[k]
        (p, { State.mkEmpty with input := l })).2.ptr ∧
      ((tapeAdvance cells)^[k] (p, { State.mkEmpty with input := l })).2.ptr ≤ n := by
    intro k hk
    have hle := ptr_iterate_le cells (p, { State.mkEmpty with input := l }) k
    change (0 : Int) - k ≤ _ ∧ _ ≤ (0 : Int) + k at hle
    omega
  rcases Nat.le_total k n with hk | hk
  · have := hbound k hk
    omega
  · rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
    have := hbound n (Nat.le_refl n)
    rw [hn] at this
    rw [Function.iterate_add_apply, hn,
      Function.iterate_fixed (show tapeAdvance cells ([], t) = ([], t) from rfl) j]
    omega

end RingState

end LeanBF
