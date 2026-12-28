/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Ring.Computes
import LeanBF.Theory.Ring.OneCell
import LeanBF.Theory.Ring.TwoCells.Tame

/-!
# Two Cells Are Not Enough

Whatever a halting program writes on two cells is at most a constant times its
input (`two_cell_bound`), so no program for two cells squares its input. With
`ring_computes`, three is the least number of unbounded cells that computes
everything (`ring_universal_iff`).

The work is in the loops. If the body has no loop in it, each round adds at most
a constant, and the number of rounds is at most linear, since a cell that ever
stops shrinking never reaches zero. If the body has one, then after one round the
two cells hold one number and a constant, and `tame_sem` says that a large number
that grows once goes on growing for ever. So in a loop that stops, a large number
only shrinks.

## Main definitions

* `Lin`: Results are at most linear in the state.
* `Stays`: Everything a halting loop reaches is at most linear.
* `Writes`: Everything written is at most a given number.
* `WritesLin`: Everything written is at most linear.

## Theorems

* `exists_iterate_zero`: How soon an iterated growing function reaches zero.
* `iterate_le`: How far a pure program gets in a number of rounds.
* `stays_of_time`: A linear number of rounds is enough.
* `stays_pure`: Loops with a pure body.
* `pt_mono`: Growing along one line is growing along another.
* `not_iter_of_grow`: A large number that grows once grows for ever.
* `pt_le`: What a line of states is bounded by.
* `stays_line`: Loops whose body ends on a line.
* `stays_iter`: All loops.
* `lin_then`: Composition is linear.
* `lin_sem`: Programs are linear.
* `loop_writes_nil`: What a loop writes with no input left.
* `loop_writes_one`: What a loop writes with one input left.
* `writes_trans`: Bounds add up along a run.
* `writes_sem`: What a program writes.
* `two_cell_bound`: What two cells can write.
* `not_ringComputesFun_square`: Two cells cannot square.
* `ring_universal_iff`: Three is the least number of cells.
-/

namespace LeanBF

namespace TwoCells

/-- Results are at most linear in the state. -/
def Lin (B : Rel Cells2) : Prop :=
  ∃ C ≥ 1, ∀ N ≥ 1, ∀ s q, s.1 ≤ N → s.2 ≤ N → B s (some q) → q.1 ≤ C * N ∧ q.2 ≤ C * N

/-- Everything a halting loop reaches is at most linear in where it starts. -/
def Stays (B : Rel Cells2) : Prop :=
  ∃ C ≥ 1, ∀ N ≥ 1, ∀ s r, s.1 ≤ N → s.2 ≤ N → Iter Prod.fst B s r →
    ∀ t, Relation.ReflTransGen (Round Prod.fst B) s t → t.1 ≤ C * N ∧ t.2 ≤ C * N

/-- A growing function that reaches zero from `a` does so within `a` rounds. -/
theorem exists_iterate_zero {φ : Nat → Nat} (hφ : Monotone φ) : ∀ (a i : Nat), φ^[i] a = 0 →
    ∃ j ≤ a, φ^[j] a = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨0, Nat.le_refl _, rfl⟩
      · have hlt : φ a < a := Nat.lt_of_not_le fun hle => by
          have h : φ^[0] a ≤ φ^[i] a := hφ.monotone_iterate_of_le_map hle (Nat.zero_le i)
          rw [hi] at h
          exact absurd (Nat.le_zero.mp h) (Nat.ne_of_gt ha)
        cases i with
        | zero => exact absurd hi (Nat.ne_of_gt ha)
        | succ i =>
            rcases ih (φ a) hlt i hi with ⟨j, hj, h⟩
            exact ⟨j + 1, by omega, h⟩

/-- A round that adds at most `L` adds at most `j * L` in `j` rounds. -/
theorem iterate_le {T : Cells2 → Cells2} {L N : Nat}
    (hT : ∀ s M, s.1 ≤ M → s.2 ≤ M → (T s).1 ≤ M + L ∧ (T s).2 ≤ M + L) {s : Cells2}
    (h1 : s.1 ≤ N) (h2 : s.2 ≤ N) : ∀ j, (T^[j] s).1 ≤ N + j * L ∧ (T^[j] s).2 ≤ N + j * L
  | 0 => ⟨by rw [Nat.zero_mul]; exact h1, by rw [Nat.zero_mul]; exact h2⟩
  | j + 1 => by
      rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc]
      exact hT _ _ (iterate_le hT h1 h2 j).1 (iterate_le hT h1 h2 j).2

/-- If a loop with a pure body stops within a linear number of rounds, it stays
    linear. -/
theorem stays_of_time {B : Rel Cells2} {T : Cells2 → Cells2} {L : Nat}
    (hB : ∀ s r, B s r → r = some (T s))
    (hT : ∀ s M, s.1 ≤ M → s.2 ≤ M → (T s).1 ≤ M + L ∧ (T s).2 ≤ M + L)
    (htime : ∀ N s k, s.1 ≤ N → s.2 ≤ N → (T^[k] s).1 = 0 →
      ∃ m ≤ 2 * (N + L) + 1, (T^[m] s).1 = 0) : Stays B := by
  refine ⟨1 + 3 * L + 2 * (L * L), by omega, fun N hN s r h1 h2 hr t ht => ?_⟩
  have hreach : ∃ j, t = T^[j] s ∧ ∀ i < j, (T^[i] s).1 ≠ 0 := by
    induction ht with
    | refl => exact ⟨0, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | tail _ h ih =>
        rcases ih with ⟨j, rfl, hj⟩
        cases hB _ _ h.2
        refine ⟨j + 1, (Function.iterate_succ_apply' T j s).symm, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hj i hi
        · exact h.1
  rcases hreach with ⟨j, rfl, hj⟩
  rcases iter_iterate hB hr with ⟨k, _, hk, _⟩
  rcases htime N s k h1 h2 hk with ⟨m, hm, h0⟩
  have hjm : j ≤ 2 * (N + L) + 1 :=
    Nat.le_trans (Nat.le_of_not_lt fun hlt => hj m hlt h0) hm
  have hbound : N + j * L ≤ (1 + 3 * L + 2 * (L * L)) * N := by
    have hL : L ≤ L * N := Nat.le_mul_of_pos_right _ hN
    have hLL : L * L ≤ L * L * N := Nat.le_mul_of_pos_right _ hN
    calc N + j * L ≤ N + (2 * (N + L) + 1) * L :=
          Nat.add_le_add_left (Nat.mul_le_mul_right L hjm) N
      _ = N + 2 * (L * N) + 2 * (L * L) + L := by ring
      _ ≤ N + 2 * (L * N) + 2 * (L * L * N) + L * N := by omega
      _ = (1 + 3 * L + 2 * (L * L)) * N := by ring
  have h := iterate_le hT h1 h2 j
  exact ⟨Nat.le_trans h.1 hbound, Nat.le_trans h.2 hbound⟩

/-- Loops with a pure body stay linear. -/
theorem stays_pure {B : Rel Cells2} (h : Pure B) : Stays B := by
  rcases h with ⟨f, g, L, hf, hg, hfL, hgL, h | h⟩
  · refine stays_of_time (T := Prod.map f g) (L := L) (fun s r hr => h s.1 s.2 r hr)
      (fun s M h1 h2 => ⟨?_, ?_⟩) fun N s k h1 _ hk => ?_
    · exact Nat.le_trans (hfL s.1) (Nat.add_le_add_right h1 L)
    · exact Nat.le_trans (hgL s.2) (Nat.add_le_add_right h2 L)
    · rw [Prod.map_iterate] at hk
      rcases exists_iterate_zero hf s.1 k hk with ⟨j, hj, h0⟩
      exact ⟨j, by omega, by rw [Prod.map_iterate]; exact h0⟩
  · refine stays_of_time (T := fun s : Cells2 => (f s.2, g s.1)) (L := L)
      (fun s r hr => h s.1 s.2 r hr) (fun s M h1 h2 => ⟨?_, ?_⟩) fun N s k h1 h2 hk => ?_
    · exact Nat.le_trans (hfL s.2) (Nat.add_le_add_right h2 L)
    · exact Nat.le_trans (hgL s.1) (Nat.add_le_add_right h1 L)
    · rcases s with ⟨x, y⟩
      have hφ : Monotone (f ∘ g) := hf.comp hg
      rcases (⟨k / 2, by omega⟩ : ∃ i, k = 2 * i ∨ k = 2 * i + 1) with ⟨i, rfl | rfl⟩
      · rw [iterate_swap] at hk
        rcases exists_iterate_zero hφ x i hk with ⟨j, hj, h0⟩
        exact ⟨2 * j, by dsimp only at h1; omega, by rw [iterate_swap]; exact h0⟩
      · have hsemi : ∀ i, f ((g ∘ f)^[i] y) = (f ∘ g)^[i] (f y) := fun i =>
          (Function.Semiconj.iterate_right (f := f) (ga := g ∘ f) (gb := f ∘ g)
            (fun _ => rfl) i).eq y
        rw [Function.iterate_succ_apply', iterate_swap] at hk
        rcases exists_iterate_zero hφ (f y) i ((hsemi i).symm.trans hk) with ⟨j, hj, h0⟩
        have hfy := hfL y
        refine ⟨2 * j + 1, by dsimp only at h2; omega, ?_⟩
        rw [Function.iterate_succ_apply', iterate_swap]
        exact (hsemi j).trans h0

/-- Growing along one line is growing along another. -/
theorem pt_mono {l l' : Bool × Nat} {a a' u u' : Nat} (h : pt l' a = pt l u)
    (h' : pt l' a' = pt l u') (hle : a ≤ a') : u ≤ u' := by
  rcases l with ⟨_ | _, c⟩ <;> rcases l' with ⟨_ | _, c'⟩ <;> cases h <;> cases h' <;>
    first
    | exact hle
    | exact Nat.le_refl _

variable {B : Rel Cells2} {l : Bool × Nat}

/-- A large number that grows once goes on growing, and the loop never stops. -/
theorem not_iter_of_grow (hfun : Functional B) {l' : Bool × Nat} {K : Nat} (hK : 1 ≤ K)
    (hline : ∀ s q, B s (some q) → ∃ v, q = pt l v)
    (hl : ∀ w ≥ K, ∀ r, B (pt l w) r → ∃ v, r = some (pt l' v))
    (hmono : ∀ w w' v v', K ≤ w → w ≤ w' → B (pt l w) (some (pt l' v)) →
      B (pt l w') (some (pt l' v')) → v ≤ v') {s : Cells2} {r : Option Cells2}
    (h : Iter Prod.fst B s r) : ∀ u u', s = pt l u → K ≤ u → u ≤ u' →
      Round Prod.fst B (pt l u) (pt l u') → False := by
  induction h with
  | stop h0 => rintro u u' rfl _ _ h; exact h.1 h0
  | quit _ h0 => rintro u u' rfl _ _ h; cases hfun _ _ _ h0 h.2
  | @next _ t r _ h0 hr ih =>
      rintro u u' rfl hKu hle h
      cases hfun _ _ _ h0 h.2
      have hne : (pt l u').1 ≠ 0 := by
        rcases l with ⟨_ | _, c⟩
        · exact h.1
        · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hK (Nat.le_trans hKu hle))
      cases hr with
      | stop h0 => exact hne h0
      | quit _ h1 => rcases hl u' (Nat.le_trans hKu hle) _ h1 with ⟨_, h2⟩; cases h2
      | next _ h1 _ =>
          rcases hline _ _ h1 with ⟨u'', rfl⟩
          rcases hl u hKu _ h.2 with ⟨a, ha⟩
          rcases hl u' (Nat.le_trans hKu hle) _ h1 with ⟨a', ha'⟩
          refine ih u' u'' rfl (Nat.le_trans hKu hle) ?_ ⟨hne, h1⟩
          refine pt_mono (Option.some.inj ha).symm (Option.some.inj ha').symm
            (hmono u u' a a' hKu hle ?_ ?_)
          · rw [← ha]; exact h.2
          · rw [← ha']; exact h1

/-- What a line of states is bounded by. -/
theorem pt_le (l : Bool × Nat) (v : Nat) :
    (pt l v).1 ≤ v + l.2 ∧ (pt l v).2 ≤ v + l.2 ∧ v ≤ (pt l v).1 + (pt l v).2 := by
  rcases l with ⟨_ | _, c⟩ <;> dsimp only [pt] <;> omega

/-- Loops whose body ends on a line stay linear. -/
theorem stays_line (hfun : Functional B) (hB : Tame B) (hlin : Lin B)
    (hline : ∀ s q, B s (some q) → ∃ v, q = pt l v) : Stays B := by
  rcases hlin with ⟨C, hC, hlin⟩
  -- Along the line, one round of a halting loop goes no higher than a constant.
  have hdown : ∃ K', ∀ v v' r, Iter Prod.fst B (pt l v) r →
      Round Prod.fst B (pt l v) (pt l v') → v' ≤ max v K' := by
    rcases hB l with ⟨K, hK⟩
    have hsmall : ∀ v v', v < max K 1 → B (pt l v) (some (pt l v')) →
        v' ≤ 2 * (C * (max K 1 + l.2)) := fun v v' hv h => by
      have hle := pt_le l v
      have h := hlin (max K 1 + l.2) (by omega) _ _ (by omega) (by omega) h
      have hle' := pt_le l v'
      omega
    rcases hK with ⟨q, hq⟩ | ⟨l', hl, hmono⟩
    · refine ⟨2 * (C * (max K 1 + l.2)) + (q.1 + q.2), fun v v' r _ h => ?_⟩
      rcases Nat.lt_or_ge v (max K 1) with hv | hv
      · have := hsmall v v' hv h.2
        omega
      · rcases hq v (by omega) _ h.2 with h' | h'
        · cases h'
        · have hle := pt_le l v'
          rw [Option.some.inj h'] at hle
          omega
    · refine ⟨2 * (C * (max K 1 + l.2)), fun v v' r hr h => ?_⟩
      rcases Nat.lt_or_ge v (max K 1) with hv | hv
      · have := hsmall v v' hv h.2
        omega
      · refine Nat.le_trans (Nat.le_of_not_lt fun hlt => ?_) (Nat.le_max_left v _)
        exact not_iter_of_grow hfun (Nat.le_max_right K 1) hline
          (fun w hw => hl w (by omega)) (fun w w' a a' hw => hmono w w' a a' (by omega)) hr
          v v' rfl hv (Nat.le_of_lt hlt) h
  rcases hdown with ⟨K', hdown⟩
  refine ⟨2 * C + K' + l.2, by omega, fun N hN s r h1 h2 hr t ht => ?_⟩
  have hNK : K' + l.2 ≤ (K' + l.2) * N := Nat.le_mul_of_pos_right _ hN
  have hNC : N ≤ C * N := Nat.le_mul_of_pos_left _ hC
  have hsum : (2 * C + K' + l.2) * N = 2 * (C * N) + (K' + l.2) * N := by ring
  rcases Relation.ReflTransGen.cases_head ht with rfl | ⟨s', hs', ht'⟩
  · omega
  · rcases hline _ _ hs'.2 with ⟨v, rfl⟩
    have hv := hlin N hN _ _ h1 h2 hs'.2
    have hle := pt_le l v
    have hall : ∃ u, t = pt l u ∧ u ≤ max v K' ∧ Iter Prod.fst B t r := by
      clear ht
      induction ht' with
      | refl => exact ⟨v, rfl, Nat.le_max_left _ _, iter_next hfun hr hs'⟩
      | tail _ h ih =>
          rcases ih with ⟨u, rfl, hu, hit⟩
          rcases hline _ _ h.2 with ⟨u', rfl⟩
          have := hdown u u' r hit h
          exact ⟨u', rfl, by omega, iter_next hfun hit h⟩
    rcases hall with ⟨u, rfl, hu, _⟩
    have hle' := pt_le l u
    omega

/-- All loops stay linear. -/
theorem stays_iter (hfun : Functional B) (hB : Tame B) (hlin : Lin B)
    (hshape : Pure B ∨ Cap B) : Stays B := by
  rcases hshape with h | ⟨c, h | h⟩
  · exact stays_pure h
  · exact stays_line (l := (false, c)) hfun hB hlin fun s q hq =>
      ⟨q.2, Prod.ext (h s q hq) rfl⟩
  · exact stays_line (l := (true, c)) hfun hB hlin fun s q hq =>
      ⟨q.1, Prod.ext rfl (h s q hq)⟩

/-- Composition is linear. -/
theorem lin_then {R S : Rel Cells2} (hR : Lin R) (hS : Lin S) : Lin (Then R S) := by
  rcases hR with ⟨C, hC, hR⟩
  rcases hS with ⟨C', hC', hS⟩
  refine ⟨C' * C, Nat.mul_pos hC' hC, fun N hN s q h1 h2 h => ?_⟩
  rcases h with ⟨_, h⟩ | ⟨t, ht, h⟩
  · cases h
  · have hb := hR N hN s t h1 h2 ht
    rw [Nat.mul_assoc]
    exact hS (C * N) (Nat.mul_pos hC hN) t q hb.1 hb.2 h

/-- Programs are linear. -/
theorem lin_sem (z : Bool) (p : Program) : Lin (Sem Prod.fst (act z) p) := by
  induction p using program_induct with
  | nil =>
      refine ⟨1, Nat.le_refl _, fun N _ s q h1 h2 h => ?_⟩
      rw [Sem] at h
      cases h
      rw [Nat.one_mul]
      exact ⟨h1, h2⟩
  | cmd c rest hc ih =>
      rw [sem_cons hc]
      refine lin_then ⟨2, by omega, fun N hN s q h1 h2 h => ?_⟩ ih
      rcases s with ⟨x, y⟩
      cases c with
      | loop b => exact absurd rfl (hc b)
      | read =>
          cases z with
          | true => cases h; dsimp only at h1 h2 ⊢; omega
          | false => cases h
      | inc_ptr | dec_ptr | inc_val | dec_val | write =>
          cases h; dsimp only at h1 h2 ⊢; omega
  | loop b rest hb ih =>
      rw [Sem]
      refine lin_then ?_ ih
      rcases stays_iter (sem_functional _ _) (tame_sem z b) hb (shape_sem z b) with ⟨C, hC, h⟩
      exact ⟨C, hC, fun N hN s q h1 h2 hr => h N hN s _ h1 h2 hr q (iter_reach hr)⟩

/-- What a run ends with and writes is at most `M`, apart from what had been
    written before. -/
def Writes (M : Nat) (s t : Real2) : Prop :=
  t.1.1 ≤ M ∧ t.1.2 ≤ M ∧ ∀ v ∈ t.2.2, v ∈ s.2.2 ∨ v ≤ M

/-- Bounds add up along a run. -/
theorem writes_trans {M M' : Nat} {s u t : Real2} (h : Writes M s u) (hM : M ≤ M')
    (h' : Writes M' u t) : Writes M' s t :=
  ⟨h'.1, h'.2.1, fun v hv => (h'.2.2 v hv).elim
    (fun hv => (h.2.2 v hv).imp id fun hle => Nat.le_trans hle hM) .inr⟩

/-- What the body of a loop does, at most. -/
def WritesLin (C : Nat) (b : Program) : Prop :=
  ∀ N ≥ 1, ∀ s t : Real2, s.1.1 ≤ N → s.1.2 ≤ N → (s.2.1 = [] ∨ ∃ n ≤ N, s.2.1 = [n]) →
    Sem curReal actReal b s (some t) → Writes (C * N) s t

/-- What a loop writes with no input left. -/
theorem loop_writes_nil {b : Program} {C D : Nat} (hC : 1 ≤ C) (hb : WritesLin C b)
    (hD : ∀ N ≥ 1, ∀ s r, s.1 ≤ N → s.2 ≤ N → Iter Prod.fst (Sem Prod.fst (act true) b) s r →
      ∀ t, Relation.ReflTransGen (Round Prod.fst (Sem Prod.fst (act true) b)) s t →
        t.1 ≤ D * N ∧ t.2 ≤ D * N) {N : Nat} (hN : 1 ≤ D * N) (hN1 : 1 ≤ N) {s₀ : Cells2}
    (h1 : s₀.1 ≤ N) (h2 : s₀.2 ≤ N) {r₀ : Option Cells2}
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
      have hw := hb (D * N) hN s u hbound.1 hbound.2 (.inl hi) h
      rcases s with ⟨c, i, o⟩
      cases hi
      rcases abs_of_real_nil b h with ⟨hi', habs⟩
      exact writes_trans hw (Nat.le_refl _) (ih hi' (hs.tail ⟨h0, habs⟩) t ht)

/-- What a loop writes with one input left. -/
theorem loop_writes_one {b : Program} {C D E : Nat} (hC : 1 ≤ C) (hD1 : 1 ≤ D) (hE1 : 1 ≤ E)
    (hb : WritesLin C b)
    (hD : ∀ N ≥ 1, ∀ s r, s.1 ≤ N → s.2 ≤ N → Iter Prod.fst (Sem Prod.fst (act true) b) s r →
      ∀ t, Relation.ReflTransGen (Round Prod.fst (Sem Prod.fst (act true) b)) s t →
        t.1 ≤ D * N ∧ t.2 ≤ D * N)
    (hE : ∀ N ≥ 1, ∀ s r, s.1 ≤ N → s.2 ≤ N → Iter Prod.fst (Sem Prod.fst (act false) b) s r →
      ∀ t, Relation.ReflTransGen (Round Prod.fst (Sem Prod.fst (act false) b)) s t →
        t.1 ≤ E * N ∧ t.2 ≤ E * N) {N n : Nat} (hN : 1 ≤ N) (hn : n ≤ N) {s₀ : Cells2}
    (h1 : s₀.1 ≤ N) (h2 : s₀.2 ≤ N) {r₀ : Option Cells2}
    (hr₀ : Iter Prod.fst (Sem Prod.fst (act false) b) s₀ r₀) {s : Real2} {r : Option Real2}
    (h : Iter curReal (Sem curReal actReal b) s r) : s.2.1 = [n] →
      Relation.ReflTransGen (Round Prod.fst (Sem Prod.fst (act false) b)) s₀ s.1 →
        ∀ t, r = some t → Writes (C * (D * (C * (E * N)))) s t := by
  have hEN : N ≤ E * N := Nat.le_mul_of_pos_left _ hE1
  have hCEN : E * N ≤ C * (E * N) := Nat.le_mul_of_pos_left _ hC
  have hle : C * (E * N) ≤ C * (D * (C * (E * N))) :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ hD1) (Nat.le_mul_of_pos_left _ hC)
  induction h with
  | stop =>
      intro _ hs t ht
      cases ht
      have hbound := hE N hN _ _ h1 h2 hr₀ _ hs
      exact ⟨by omega, by omega, fun _ => .inl⟩
  | quit => intro _ _ t ht; cases ht
  | @next s u _ h0 h hr ih =>
      intro hi hs t ht
      have hbound := hE N hN _ _ h1 h2 hr₀ _ hs
      have hw := hb (E * N) (by omega) s u hbound.1 hbound.2
        (.inr ⟨n, by omega, hi⟩) h
      rcases s with ⟨c, i, o⟩
      cases hi
      refine writes_trans hw hle ?_
      rcases abs_of_real_one n b h with ⟨hi', habs⟩ | ⟨hi', _⟩
      · exact ih hi' (hs.tail ⟨h0, habs⟩) t ht
      · -- This round used up the input, and the rest of the loop starts afresh.
        cases ht
        have hpos : 1 ≤ C * (E * N) := by omega
        exact loop_writes_nil hC hb hD (Nat.mul_pos hD1 hpos) hpos hw.1 hw.2.1
          (iter_of_real_nil hi' hr).2 hr hi' .refl t rfl

/-- What a program ends with and writes is at most linear. -/
theorem writes_sem (p : Program) : ∃ C ≥ 1, WritesLin C p := by
  induction p using program_induct with
  | nil =>
      refine ⟨1, Nat.le_refl _, fun N _ s t h1 h2 _ h => ?_⟩
      rw [Sem] at h
      cases h
      rw [Nat.one_mul]
      exact ⟨h1, h2, fun _ => .inl⟩
  | cmd c rest hc ih =>
      rcases ih with ⟨C, hC, ih⟩
      refine ⟨C * 2, by omega, fun N hN s t h1 h2 hi h => ?_⟩
      rw [sem_cons hc] at h
      rcases h with ⟨_, h⟩ | ⟨u, hu, h⟩
      · cases h
      · rcases s with ⟨⟨x, y⟩, i, o⟩
        dsimp only at h1 h2 hi
        have hstep : Writes (2 * N) ((x, y), i, o) u ∧
            (u.2.1 = [] ∨ ∃ n ≤ 2 * N, u.2.1 = [n]) := by
          have hi2 : i = [] ∨ ∃ n ≤ 2 * N, i = [n] :=
            hi.imp id fun ⟨n, hn, h⟩ => ⟨n, by omega, h⟩
          cases c with
          | loop b => exact absurd rfl (hc b)
          | read =>
              cases hu
              rcases hi with rfl | ⟨n, hn, rfl⟩
              · exact ⟨⟨Nat.zero_le _, (by omega : y ≤ 2 * N), fun _ => .inl⟩, .inl rfl⟩
              · exact ⟨⟨(by omega : n ≤ 2 * N), (by omega : y ≤ 2 * N), fun _ => .inl⟩, .inl rfl⟩
          | write =>
              cases hu
              refine ⟨⟨(by omega : x ≤ 2 * N), (by omega : y ≤ 2 * N), fun v hv => ?_⟩, hi2⟩
              rcases List.mem_cons.mp hv with rfl | hv
              · exact .inr (by omega)
              · exact .inl hv
          | inc_ptr | dec_ptr =>
              cases hu
              exact ⟨⟨(by omega : y ≤ 2 * N), (by omega : x ≤ 2 * N), fun _ => .inl⟩, hi2⟩
          | inc_val =>
              cases hu
              exact ⟨⟨(by omega : x + 1 ≤ 2 * N), (by omega : y ≤ 2 * N), fun _ => .inl⟩, hi2⟩
          | dec_val =>
              cases hu
              exact ⟨⟨(by omega : x - 1 ≤ 2 * N), (by omega : y ≤ 2 * N), fun _ => .inl⟩, hi2⟩
        rw [Nat.mul_assoc]
        exact writes_trans hstep.1 (Nat.le_mul_of_pos_left _ hC)
          (ih (2 * N) (by omega) u t hstep.1.1 hstep.1.2.1 hstep.2 h)
  | loop b rest hb ih =>
      rcases hb with ⟨C, hC, hb⟩
      rcases ih with ⟨C', hC', ih⟩
      rcases stays_iter (sem_functional _ _) (tame_sem true b) (lin_sem true b)
        (shape_sem true b) with ⟨D, hD1, hD⟩
      rcases stays_iter (sem_functional _ _) (tame_sem false b) (lin_sem false b)
        (shape_sem false b) with ⟨E, hE1, hE⟩
      refine ⟨C' * (C * (D * (C * E))),
        Nat.mul_pos hC' (Nat.mul_pos hC (Nat.mul_pos hD1 (Nat.mul_pos hC hE1))),
        fun N hN s t h1 h2 hi h => ?_⟩
      rw [Sem] at h
      rcases h with ⟨_, h⟩ | ⟨u, hu, h⟩
      · cases h
      · have hEN : N ≤ E * N := Nat.le_mul_of_pos_left _ hE1
        have hCEN : E * N ≤ C * (E * N) := Nat.le_mul_of_pos_left _ hC
        have hle : C * (E * N) ≤ C * (D * (C * (E * N))) :=
          Nat.le_trans (Nat.le_mul_of_pos_left _ hD1) (Nat.le_mul_of_pos_left _ hC)
        have hloop : Writes (C * (D * (C * (E * N)))) s u ∧ (u.2.1 = [] ∨ u.2.1 = s.2.1) := by
          rcases hi with hi | ⟨n, hn, hi⟩
          · have hrun := iter_of_real_nil hi hu
            exact ⟨loop_writes_nil hC hb hD (Nat.mul_pos hD1 (by omega)) (by omega)
              (Nat.le_trans h1 (Nat.le_trans hEN hCEN))
              (Nat.le_trans h2 (Nat.le_trans hEN hCEN)) hrun.2 hu hi .refl u rfl, .inl hrun.1⟩
          · rcases iter_of_real_one hi hu with ⟨r, hr⟩
            refine ⟨loop_writes_one hC hD1 hE1 hb hD hE hN hn h1 h2 hr hu hi .refl u rfl, ?_⟩
            rcases s with ⟨c, i, o⟩
            cases hi
            have hrun := abs_of_real_one n [.loop b] (c := c) (o := o) (t := u)
              (by rw [Sem]; exact .inr ⟨u, hu, by rw [Sem]⟩)
            exact hrun.elim (fun h => .inr h.1) fun h => .inl h.1
        have hi' : u.2.1 = [] ∨ ∃ n ≤ C * (D * (C * (E * N))), u.2.1 = [n] := by
          rcases hloop.2 with h | h
          · exact .inl h
          · rw [h]
            exact hi.imp id fun ⟨n, hn, h⟩ => ⟨n, by omega, h⟩
        rw [show C' * (C * (D * (C * E))) * N = C' * (C * (D * (C * (E * N)))) by ring]
        exact writes_trans hloop.1 (Nat.le_mul_of_pos_left _ hC')
          (ih _ (by omega) u t hloop.1.1 hloop.1.2.1 hi' h)

end TwoCells

open RingState TwoCells

/-- What two cells can write: at most a constant times the input. -/
theorem two_cell_bound (B : Program) : ∃ C, ∀ n t,
    RingRunsTo .unbounded (B, blank 2 [n]) t → ∀ x ∈ t.output, x ≤ C * (n + 1) := by
  rcases writes_sem B with ⟨C, _, hC⟩
  refine ⟨C, fun n t h x hx => ?_⟩
  rcases sem_of_ring h (s := ((0, 0), [n], [])) ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
    with ⟨t', ht, _, hout, _⟩
  have hw := hC (n + 1) (Nat.succ_pos n) _ _ (Nat.zero_le _) (Nat.zero_le _)
    (.inr ⟨n, Nat.le_succ n, rfl⟩) ht
  rw [hout] at hx
  exact (hw.2.2 x hx).elim (fun h => nomatch h) id

/-- No program for two cells squares its input. -/
theorem not_ringComputesFun_square (B : Program) :
    ¬RingComputesFun 2 B fun n => Part.some (n * n) := by
  intro h
  rcases two_cell_bound B with ⟨C, hC⟩
  rcases ((h (2 * C + 1)).2 _).mpr (Part.mem_some _) with ⟨t, ht, hout⟩
  have hle := hC _ t ht _ (hout ▸ List.mem_cons_self)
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
