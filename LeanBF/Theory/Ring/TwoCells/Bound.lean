/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Ring.Computes
import LeanBF.Theory.Ring.OneCell
import LeanBF.Theory.Ring.TwoCells.Linear

/-!
# Two Cells Are Not Enough

Whatever a halting program writes on two cells is at most a constant times its
input (`two_cell_bound`), so no program for two cells squares its input. With
`ring_computes`, three is the least number of unbounded cells that computes
everything (`ring_universal_iff`).

`Theory.Ring.TwoCells.Linear` bounds the cells of a program that has no input
left, or that reads nothing. Here the bounds are put together, by induction on how
much input is left: a loop leaves its input alone for some rounds, then has a
round that reads, and then there is less input.

## Main definitions

* `Writes`: What a run ends with and writes is at most `M`, apart from what had been written
  before.
* `WritesLin`: With at most `k` inputs left, a program ends with and writes at most `C` times the
  cells and the input.

## Theorems

* `writes_trans`: Bounds add up along a run.
* `loop_writes_nil`: What a loop writes with no input left.
* `loop_writes_cons`: What a loop writes with input left.
* `writes_weaken`: A larger bound is a bound.
* `writes_of_loops`: If the loops of a program write at most `X` times the state in any run that
  has read something, or that had nothing to read, then this bounds the program.
* `writes_sem`: What a program ends with and writes is at most linear, for any amount of input.
* `two_cell_bound`: What two cells can write: at most a constant times the input, where the
  constant depends only on the program and the number of inputs.
* `not_ringComputesFun_square`: No program for two cells squares its input.
* `ring_universal_iff`: Three is the least number of unbounded cells that computes every partial
  recursive function.
-/

namespace LeanBF

namespace TwoCells

/-- What a run ends with and writes is at most `M`, apart from what had been
    written before. -/
def Writes (M : Nat) (s t : Real2) : Prop :=
  t.1.1 ≤ M ∧ t.1.2 ≤ M ∧ ∀ v ∈ t.2.2, v ∈ s.2.2 ∨ v ≤ M

/-- Bounds add up along a run. -/
theorem writes_trans {M M' : Nat} {s u t : Real2} (h : Writes M s u) (hM : M ≤ M')
    (h' : Writes M' u t) : Writes M' s t :=
  ⟨h'.1, h'.2.1, fun v hv => (h'.2.2 v hv).elim
    (fun hv => (h.2.2 v hv).imp id fun hle => Nat.le_trans hle hM) .inr⟩

/-- With at most `k` inputs left, a program ends with and writes at most `C` times
    the cells and the input. -/
def WritesLin (k C : Nat) (b : Program) : Prop :=
  ∀ N ≥ 1, ∀ s t : Real2, s.1.1 ≤ N → s.1.2 ≤ N → s.2.1.length ≤ k → (∀ n ∈ s.2.1, n ≤ N) →
    Sem curReal actReal b s (some t) → Writes (C * N) s t

/-- What a loop writes with no input left. -/
theorem loop_writes_nil {b : Program} {C D : Nat} (hC : 1 ≤ C) (hb : WritesLin 0 C b)
    (hD : Stays D (Sem Prod.fst (act true) b)) {N : Nat} (hN : 1 ≤ D * N) (hN1 : 1 ≤ N)
    {s₀ : Cells2} (h1 : s₀.1 ≤ N) (h2 : s₀.2 ≤ N) {r₀ : Option Cells2}
    (hr₀ : Iter Prod.fst (Sem Prod.fst (act true) b) s₀ r₀) {s : Real2} {r : Option Real2}
    (h : Iter curReal (Sem curReal actReal b) s r) : s.2.1 = [] →
      Relation.ReflTransGen (Round Prod.fst (Sem Prod.fst (act true) b)) s₀ s.1 →
        ∀ t, r = some t → Writes (C * (D * N)) s t := by
  have hle : D * N ≤ C * (D * N) := Nat.le_mul_of_pos_left _ hC
  induction h with
  | stop =>
      intro _ hs t ht
      cases ht
      have hbound := hD N hN1 _ _ h1 h2 hr₀ _ hs
      exact ⟨Nat.le_trans hbound.1 hle, Nat.le_trans hbound.2 hle, fun _ => .inl⟩
  | quit => intro _ _ t ht; cases ht
  | @next s u _ h0 h _ ih =>
      intro hi hs t ht
      have hbound := hD N hN1 _ _ h1 h2 hr₀ _ hs
      have hw := hb (D * N) hN s u hbound.1 hbound.2 (by rw [hi]; exact Nat.le_refl 0)
        (by rw [hi]; exact nofun) h
      rcases s with ⟨c, i, o⟩
      cases hi
      rcases abs_of_real_nil b h with ⟨hi', habs⟩
      exact writes_trans hw (Nat.le_refl _) (ih hi' (hs.tail ⟨h0, habs⟩) t ht)

/-- What a loop writes with input left. `X` is what it writes with less. -/
theorem loop_writes_cons {b : Program} {k C D X : Nat} (hC : 1 ≤ C) (hD1 : 1 ≤ D) (hX1 : 1 ≤ X)
    (hb : WritesLin (k + 1) C b) (hX : WritesLin k X [.loop b])
    (hD : Stays D (Sem Prod.fst (act false) b)) {N : Nat} (hN : 1 ≤ N) {i : List Nat}
    (hi0 : i ≠ []) (hik : i.length ≤ k + 1) (hiN : ∀ n ∈ i, n ≤ N) {s₀ : Cells2}
    (h1 : s₀.1 ≤ N) (h2 : s₀.2 ≤ N) {r₀ : Option Cells2}
    (hr₀ : Iter Prod.fst (Sem Prod.fst (act false) b) s₀ r₀) {s : Real2} {r : Option Real2}
    (h : Iter curReal (Sem curReal actReal b) s r) : s.2.1 = i →
      Relation.ReflTransGen (Round Prod.fst (Sem Prod.fst (act false) b)) s₀ s.1 →
        ∀ t, r = some t → Writes (X * (C * (D * N))) s t := by
  have hDN : N ≤ D * N := Nat.le_mul_of_pos_left _ hD1
  have hCDN : D * N ≤ C * (D * N) := Nat.le_mul_of_pos_left _ hC
  have hle : C * (D * N) ≤ X * (C * (D * N)) := Nat.le_mul_of_pos_left _ hX1
  induction h with
  | stop =>
      intro _ hs t ht
      cases ht
      have hbound := hD N hN _ _ h1 h2 hr₀ _ hs
      exact ⟨by omega, by omega, fun _ => .inl⟩
  | quit => intro _ _ t ht; cases ht
  | @next s u _ h0 h hr ih =>
      intro hi hs t ht
      have hbound := hD N hN _ _ h1 h2 hr₀ _ hs
      have hin : ∀ n ∈ i, n ≤ D * N := fun n hn => Nat.le_trans (hiN n hn) hDN
      have hw := hb (D * N) (by omega) s u hbound.1 hbound.2 (by rw [hi]; exact hik)
        (by rw [hi]; exact hin) h
      have hsuf := input_suffix b h
      rcases s with ⟨c, i', o⟩
      cases hi
      refine writes_trans hw hle ?_
      rcases abs_of_real_cons hi0 b h with ⟨hi', habs⟩ | ⟨hi', _⟩
      · exact ih hi' (hs.tail ⟨h0, habs⟩) t ht
      · -- This round used some input, and the rest of the loop starts afresh.
        cases ht
        exact hX (C * (D * N)) (by omega) u t hw.1 hw.2.1 (by omega)
          (fun n hn => Nat.le_trans (hin n (hsuf.subset hn)) hCDN)
          (by rw [Sem]; exact .inr ⟨t, hr, by rw [Sem]⟩)

/-- A larger bound is a bound. -/
theorem writes_weaken {k C C' : Nat} {p : Program} (h : WritesLin k C p) (hle : C ≤ C') :
    WritesLin k C' p := fun N hN s t h1 h2 hi hn ht =>
  have hw := h N hN s t h1 h2 hi hn ht
  have hmul : C * N ≤ C' * N := Nat.mul_le_mul_right N hle
  ⟨Nat.le_trans hw.1 hmul, Nat.le_trans hw.2.1 hmul,
    fun v hv => (hw.2.2 v hv).imp id fun h => Nat.le_trans h hmul⟩

/-- If the loops of a program write at most `X` times the state in any run that has
    read something, or that had nothing to read, then this bounds the program. -/
theorem writes_of_loops {k X m : Nat} (hX1 : 1 ≤ X)
    (hloop : ∀ b C, cost [.loop b] ≤ m → 1 ≤ C → WritesLin k C b → ∀ N ≥ 1, ∀ s t : Real2,
      s.1.1 ≤ N → s.1.2 ≤ N → s.2.1.length ≤ k → (∀ n ∈ s.2.1, n ≤ N) →
      Iter curReal (Sem curReal actReal b) s (some t) →
        Writes (X * (C * (grow^[2 * cost b + 1] 1 * N))) s t) (p : Program) :
    cost p ≤ m → WritesLin k (grow^[cost p] X) p := by
  have hle : ∀ j, X ≤ grow^[j] X := fun j => iterate_grow (Nat.zero_le j) X
  induction p using program_induct with
  | nil =>
      refine fun _ => writes_weaken (C := 1) (fun N _ s t h1 h2 _ _ h => ?_)
        (Nat.le_trans hX1 (hle _))
      rw [Sem] at h
      cases h
      rw [Nat.one_mul]
      exact ⟨h1, h2, fun _ => .inl⟩
  | cmd c rest hc ih =>
      intro hm
      rw [cost_cons hc] at hm
      have ih := ih (by omega)
      have hC := Nat.le_trans hX1 (hle (cost rest))
      refine writes_weaken (C := grow^[cost rest] X * 2) (fun N hN s t h1 h2 hi hn h => ?_) ?_
      swap
      · have hg := grow_cubic (grow^[cost rest] X)
        have hmono := iterate_grow (show cost rest + 1 ≤ cost (c :: rest) by
          rw [cost_cons hc]; omega) X
        rw [Function.iterate_succ_apply'] at hmono
        omega
      generalize grow^[cost rest] X = C at hC ih
      rw [sem_cons hc] at h
      rcases h with ⟨_, h⟩ | ⟨u, hu, h⟩
      · cases h
      · rcases s with ⟨⟨x, y⟩, i, o⟩
        dsimp only at h1 h2 hi hn
        have hn2 : ∀ n ∈ i, n ≤ 2 * N := fun n hi => by have := hn n hi; omega
        have hstep : Writes (2 * N) ((x, y), i, o) u ∧
            u.2.1.length ≤ k ∧ ∀ n ∈ u.2.1, n ≤ 2 * N := by
          cases c with
          | loop b => exact absurd rfl (hc b)
          | read =>
              cases hu
              refine ⟨⟨?_, (by omega : y ≤ 2 * N), fun _ => .inl⟩, ?_,
                fun n h => hn2 n (List.mem_of_mem_tail h)⟩
              · rcases i with _ | ⟨a, i⟩
                · exact Nat.zero_le _
                · exact hn2 a List.mem_cons_self
              · exact Nat.le_trans (List.tail_suffix i).length_le hi
          | write =>
              cases hu
              refine ⟨⟨(by omega : x ≤ 2 * N), (by omega : y ≤ 2 * N), fun v hv => ?_⟩, hi, hn2⟩
              rcases List.mem_cons.mp hv with rfl | hv
              · exact .inr (by omega)
              · exact .inl hv
          | inc_ptr | dec_ptr =>
              cases hu
              exact ⟨⟨(by omega : y ≤ 2 * N), (by omega : x ≤ 2 * N), fun _ => .inl⟩, hi, hn2⟩
          | inc_val =>
              cases hu
              exact ⟨⟨(by omega : x + 1 ≤ 2 * N), (by omega : y ≤ 2 * N), fun _ => .inl⟩, hi, hn2⟩
          | dec_val =>
              cases hu
              exact ⟨⟨(by omega : x - 1 ≤ 2 * N), (by omega : y ≤ 2 * N), fun _ => .inl⟩, hi, hn2⟩
        rw [Nat.mul_assoc]
        exact writes_trans hstep.1 (Nat.le_mul_of_pos_left _ hC)
          (ih (2 * N) (by omega) u t hstep.1.1 hstep.1.2.1 hstep.2.1 hstep.2.2 h)
  | loop b rest hb ih =>
      intro hm
      have hcost : cost (.loop b :: rest) = 4 * cost b + cost rest + 4 := by rw [cost]
      have hpos : ∀ p, 1 ≤ cost p := fun p => by
        induction p using program_induct with
        | nil => rw [cost]
        | cmd c rest hc _ => rw [cost_cons hc]; omega
        | loop b rest _ _ => rw [cost]; omega
      have hr1 := hpos rest
      have hb := hb (by omega)
      have ih := ih (by omega)
      have hC := Nat.le_trans hX1 (hle (cost b))
      have hC' := Nat.le_trans hX1 (hle (cost rest))
      have hD1 : 1 ≤ grow^[2 * cost b + 1] 1 := iterate_grow (Nat.zero_le _) 1
      have hloop := hloop b _ (by rw [cost, cost]; omega) hC hb
      have hfive : grow^[cost rest] X * (X * (grow^[cost b] X * grow^[2 * cost b + 1] 1)) ≤
          grow^[cost (.loop b :: rest)] X := by
        have hY : ∀ j ≤ 2 * cost b + cost rest + 1,
            grow^[j] X ≤ grow^[2 * cost b + cost rest + 1] X := fun j hj => iterate_grow hj X
        have hY1 := Nat.le_trans hX1 (hle (2 * cost b + cost rest + 1))
        have hD : grow^[2 * cost b + 1] 1 ≤ grow^[2 * cost b + cost rest + 1] X :=
          Nat.le_trans (grow_monotone.iterate _ hX1) (hY _ (by omega))
        refine Nat.le_trans (Nat.mul_le_mul (hY _ (by omega)) (Nat.mul_le_mul (hle _)
          (Nat.mul_le_mul (hY _ (by omega)) (Nat.le_trans hD (Nat.le_mul_of_pos_left _ hY1)))))
          (Nat.le_trans (grow_five _) ?_)
        rw [← Function.iterate_succ_apply' grow, hcost]
        exact iterate_grow (by omega) X
      refine writes_weaken (fun N hN s t h1 h2 hi hn h => ?_) hfive
      generalize grow^[cost rest] X = C' at hC' ih
      generalize grow^[cost b] X = C at hC hb hloop
      generalize grow^[2 * cost b + 1] 1 = D at hD1 hloop
      rw [Sem] at h
      rcases h with ⟨_, h⟩ | ⟨u, hu, h⟩
      · cases h
      · have hDN : N ≤ D * N := Nat.le_mul_of_pos_left _ hD1
        have hCDN : D * N ≤ C * (D * N) := Nat.le_mul_of_pos_left _ hC
        have hXN : C * (D * N) ≤ X * (C * (D * N)) := Nat.le_mul_of_pos_left _ hX1
        have hw := hloop N hN s u h1 h2 hi hn hu
        have hsuf := iter_input_suffix hu
        rw [show C' * (X * (C * D)) * N = C' * (X * (C * (D * N))) by ring]
        exact writes_trans hw (Nat.le_mul_of_pos_left _ hC')
          (ih _ (by omega) u t hw.1 hw.2.1 (Nat.le_trans hsuf.length_le hi)
            (fun n h => Nat.le_trans (hn n (hsuf.subset h)) (by omega)) h)

/-- What a program ends with and writes is at most linear, for any amount of
    input. -/
theorem writes_sem (m : Nat) : ∀ (k : Nat) (p : Program), cost p ≤ m →
    WritesLin k (grow^[m * (k + 1)] 1) p := by
  have hle : ∀ j, 1 ≤ grow^[j] 1 := fun j => iterate_grow (Nat.zero_le j) 1
  intro k
  induction k with
  | zero =>
      refine fun p hp => writes_weaken (writes_of_loops (m := m) (Nat.le_refl 1)
        (fun b C _ hC hb N hN s t h1 h2 hi _ h => ?_) p hp) (iterate_grow (by omega) 1)
      have hi : s.2.1 = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hi)
      rw [Nat.one_mul]
      exact loop_writes_nil hC hb (stays_sem true b) (Nat.mul_pos (hle _) hN) hN h1 h2
        (iter_of_real_nil hi h).2 h hi .refl t rfl
  | succ k ih =>
      refine fun p hp => writes_weaken (writes_of_loops (m := m) (hle (m * (k + 1)))
        (fun b C hbm hC hb N hN s t h1 h2 hi hn h => ?_) p hp) ?_
      · by_cases h0 : s.2.1 = []
        · have hw := loop_writes_nil hC (fun N hN s t h1 h2 hi hn h =>
              hb N hN s t h1 h2 (Nat.le_trans hi (Nat.zero_le _)) hn h) (stays_sem true b)
            (Nat.mul_pos (hle _) hN) hN h1 h2 (iter_of_real_nil h0 h).2 h h0 .refl t rfl
          have hmul := Nat.le_mul_of_pos_left (C * (grow^[2 * cost b + 1] 1 * N))
            (hle (m * (k + 1)))
          exact ⟨Nat.le_trans hw.1 hmul, Nat.le_trans hw.2.1 hmul,
            fun v hv => (hw.2.2 v hv).imp id fun h => Nat.le_trans h hmul⟩
        · rcases iter_of_real_cons h0 h with ⟨r, hr⟩
          exact loop_writes_cons hC (hle _) (hle _) hb (ih _ hbm) (stays_sem false b) hN h0 hi hn
            h1 h2 hr h rfl .refl t rfl
      · rw [← Function.iterate_add_apply]
        exact iterate_grow (by rw [Nat.mul_succ m (k + 1)]; omega) 1

end TwoCells

open RingState TwoCells

/-- What two cells can write: at most a constant times the input, where the
    constant depends only on the program and the number of inputs. -/
theorem two_cell_bound {B : Program} {m n : Nat} {l : List Nat} {t : RingState}
    (hm : cost B ≤ m) (hl : ∀ x ∈ l, x ≤ n) (h : RingRunsTo .unbounded (B, blank 2 l) t) :
    ∀ x ∈ t.output, x ≤ grow^[m * (l.length + 1)] 1 * (n + 1) := by
  intro x hx
  rcases sem_of_ring h (s := ((0, 0), l, [])) ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    with ⟨t', ht, _, hout, _⟩
  have hw := writes_sem m l.length B hm (n + 1) (Nat.succ_pos n) _ _ (Nat.zero_le _)
    (Nat.zero_le _) (Nat.le_refl _) (fun x hx => Nat.le_succ_of_le (hl x hx)) ht
  rw [hout] at hx
  exact (hw.2.2 x hx).elim (fun h => nomatch h) id

/-- No program for two cells squares its input. -/
theorem not_ringComputesFun_square (B : Program) :
    ¬RingComputesFun 2 B fun n => Part.some (n * n) := by
  intro h
  have hC : ∃ C, C = grow^[cost B * 2] 1 := ⟨_, rfl⟩
  rcases hC with ⟨C, hC⟩
  rcases ((h (2 * C + 1)).2 _).mpr (Part.mem_some _) with ⟨t, ht, hout⟩
  have hle : (2 * C + 1) * (2 * C + 1) ≤ grow^[cost B * 2] 1 * (2 * C + 1 + 1) :=
    two_cell_bound (Nat.le_refl _) (fun x hx => Nat.le_of_eq (List.mem_singleton.mp hx)) ht _
      (hout ▸ List.mem_cons_self)
  rw [← hC] at hle
  have hlt : C * (2 * C + 1 + 1) < (2 * C + 1) * (2 * C + 1) := by
    rw [show (2 * C + 1) * (2 * C + 1) = C * (2 * C + 1 + 1) + (2 * (C * C) + 2 * C + 1) by ring]
    omega
  omega

/-- Three is the least number of unbounded cells that computes every partial
    recursive function. -/
theorem ring_universal_iff {size : Nat} (hsize : 1 ≤ size) :
    (∀ f : Nat →. Nat, Nat.Partrec f → ∃ B : Program, RingComputesFun size B f) ↔ 3 ≤ size := by
  refine ⟨fun h => Nat.le_of_not_lt fun hlt => ?_, fun h f hf =>
    (partrec_iff_ring h f).mp hf⟩
  rcases (by omega : size = 1 ∨ size = 2) with rfl | rfl
  · rcases one_cell_not_enough with ⟨f, hf, hno⟩
    rcases h f hf with ⟨B, hB⟩
    exact hno B hB
  · rcases h _ (Partrec.nat_iff.mp
      (Primrec.nat_mul.comp Primrec.id Primrec.id).to_comp.partrec) with ⟨B, hB⟩
    exact not_ringComputesFun_square B hB

end LeanBF
