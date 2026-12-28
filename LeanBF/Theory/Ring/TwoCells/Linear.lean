/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Ring.TwoCells.Tame

/-!
# Loops on Two Cells Stay Linear

A program on two cells makes a number at most a constant times larger, and so does
a loop that halts, all the way through (`good_sem`, `stays_sem`).

If the body of a loop is pure, each round adds at most a constant, and the number
of rounds is at most linear. If it is not, then after one round the two cells hold
one number and a constant, and a large number that grows once goes on growing for
ever. So in a loop that stops, a large number only shrinks.

The constant is explicit: apply `grow` as many times as `cost` says. That matters
in `Theory.Ring.TwoCells.Decidable`, where an algorithm computes it.

## Main definitions

* `Lin`: Results are at most `D` times the state.
* `Stays`: Everything a halting loop reaches is at most `D` times where it starts.
* `grow`: A bound that covers what one more command or loop can do.
* `Good`: All that is needed to know about a program: it is tame, linear, and pure or not.
* `cost`: How often to apply `grow`.

## Theorems

* `iterate_le`: A round that adds at most `L` adds at most `j * L` in `j` rounds.
* `stays_of_time`: If a loop with a pure body stops within a linear number of rounds, it stays
  linear.
* `stays_pure`: Loops with a pure body stay linear.
* `pt_mono`: Growing along one line is growing along another.
* `not_iter_of_grow`: A large number that grows once goes on growing, and the loop never stops.
* `pt_le`: What a line of states is bounded by.
* `stays_line`: Loops whose body ends on a line stay linear.
* `grow_cubic`: It is more than a cubic.
* `grow_five`: It is more than a fifth power.
* `grow_monotone`: It grows with its argument.
* `le_grow`: It is at least its argument.
* `iterate_grow`: More rounds of `grow` give more.
* `lin_weaken`: A larger bound is a bound.
* `good_weaken`: The same for all that is needed.
* `good_then`: Composition.
* `stays_iter`: Loops stay linear.
* `good_iter`: Loops.
* `cost_cons`: The cost of a command.
* `good_act`: Commands.
* `good_sem`: Every program is tame and linear.
* `stays_sem`: Every loop stays linear.
-/

namespace LeanBF

namespace TwoCells

/-- Results are at most `D` times the state. -/
def Lin (D : Nat) (B : Rel Cells2) : Prop :=
  ∀ N ≥ 1, ∀ s q, s.1 ≤ N → s.2 ≤ N → B s (some q) → q.1 ≤ D * N ∧ q.2 ≤ D * N

/-- Everything a halting loop reaches is at most `D` times where it starts. -/
def Stays (D : Nat) (B : Rel Cells2) : Prop :=
  ∀ N ≥ 1, ∀ s r, s.1 ≤ N → s.2 ≤ N → Iter Prod.fst B s r →
    ∀ t, Relation.ReflTransGen (Round Prod.fst B) s t → t.1 ≤ D * N ∧ t.2 ≤ D * N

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
      ∃ m ≤ 2 * (N + L) + 1, (T^[m] s).1 = 0) : Stays (1 + 3 * L + 2 * (L * L)) B := by
  intro N hN s r h1 h2 hr t ht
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
theorem stays_pure {B : Rel Cells2} {L : Nat} (h : Pure L B) :
    Stays (1 + 3 * L + 2 * (L * L)) B := by
  have hzero : ∀ v w : Nat, v ≤ w → w = 0 → v = 0 := fun v w hle h => by omega
  rcases h with ⟨f, g, hf, hg, h | h⟩
  · refine stays_of_time (T := Prod.map f g) (L := L) (fun s r hr => h s.1 s.2 r hr)
      (fun s M h1 h2 => ⟨?_, ?_⟩) fun N s k h1 _ hk => ?_
    · exact Nat.le_trans ((shift_near hf s.1).1) (Nat.add_le_add_right h1 L)
    · exact Nat.le_trans ((shift_near hg s.2).1) (Nat.add_le_add_right h2 L)
    · rw [Prod.map_iterate] at hk
      rcases exists_iterate_low (shift_monotone hf) hzero s.1 k hk with ⟨j, hj, h0⟩
      exact ⟨j, by omega, by rw [Prod.map_iterate]; exact h0⟩
  · refine stays_of_time (T := fun s : Cells2 => (f s.2, g s.1)) (L := L)
      (fun s r hr => h s.1 s.2 r hr) (fun s M h1 h2 => ⟨?_, ?_⟩) fun N s k h1 h2 hk => ?_
    · exact Nat.le_trans ((shift_near hf s.2).1) (Nat.add_le_add_right h2 L)
    · exact Nat.le_trans ((shift_near hg s.1).1) (Nat.add_le_add_right h1 L)
    · rcases s with ⟨x, y⟩
      have hφ : Monotone (f ∘ g) := (shift_monotone hf).comp (shift_monotone hg)
      rcases (⟨k / 2, by omega⟩ : ∃ i, k = 2 * i ∨ k = 2 * i + 1) with ⟨i, rfl | rfl⟩
      · rw [iterate_swap] at hk
        rcases exists_iterate_low hφ hzero x i hk with ⟨j, hj, h0⟩
        exact ⟨2 * j, by dsimp only at h1; omega, by rw [iterate_swap]; exact h0⟩
      · have hsemi : ∀ i, f ((g ∘ f)^[i] y) = (f ∘ g)^[i] (f y) := fun i =>
          (Function.Semiconj.iterate_right (f := f) (ga := g ∘ f) (gb := f ∘ g)
            (fun _ => rfl) i).eq y
        rw [Function.iterate_succ_apply', iterate_swap] at hk
        rcases exists_iterate_low hφ hzero (f y) i ((hsemi i).symm.trans hk) with ⟨j, hj, h0⟩
        have hfy := (shift_near hf y).1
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
theorem stays_line (hfun : Functional B) {D D' E : Nat} (hB : Tame D' D B) (hlin : Lin D B)
    (hl2 : l.2 ≤ D) (hD : 1 ≤ D) (hDD : D ≤ D') (hE : 4 * (D' * D') + 5 * D' ≤ E)
    (hline : ∀ s q, B s (some q) → ∃ v, q = pt l v) : Stays E B := by
  have hle1 : D * (D' + D) ≤ 2 * (D' * D') := by
    calc D * (D' + D) ≤ D' * (D' + D') := Nat.mul_le_mul hDD (by omega)
      _ = 2 * (D' * D') := by ring
  -- Along the line, one round of a halting loop goes no higher than a constant.
  have hdown : ∀ v v' r, Iter Prod.fst B (pt l v) r → Round Prod.fst B (pt l v) (pt l v') →
      v' ≤ max v (4 * (D' * D') + 2 * D') := by
    have hsmall : ∀ v v', v < D' → B (pt l v) (some (pt l v')) → v' ≤ 4 * (D' * D') :=
      fun v v' hv h => by
        have hle := pt_le l v
        have h := hlin (D' + D) (by omega) _ _ (by omega) (by omega) h
        have hle' := pt_le l v'
        omega
    intro v v' r hr h
    rcases Nat.lt_or_ge v D' with hv | hv
    · have := hsmall v v' hv h.2
      omega
    · rcases hB l hl2 with ⟨q, h1, h2, hq⟩ | ⟨l', _, hl, hmono⟩
      · rcases hq v hv _ h.2 with h' | h'
        · cases h'
        · have hle := pt_le l v'
          rw [Option.some.inj h'] at hle
          omega
      · refine Nat.le_trans (Nat.le_of_not_lt fun hlt => ?_) (Nat.le_max_left v _)
        exact not_iter_of_grow hfun (Nat.le_trans hD hDD) hline
          (fun w hw r hr => (hl w hw r hr).imp fun _ h => h.1) hmono hr
          v v' rfl hv (Nat.le_of_lt hlt) h
  intro N hN s r h1 h2 hr t ht
  have hNK : 4 * (D' * D') + 5 * D' ≤ E * N := Nat.le_trans hE (Nat.le_mul_of_pos_right _ hN)
  have hsum : 2 * (D * N) + (4 * (D' * D') + 3 * D') ≤ E * N := by
    calc 2 * (D * N) + (4 * (D' * D') + 3 * D')
        ≤ 2 * (D' * N) + (4 * (D' * D') + 3 * D') * N := Nat.add_le_add
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right N hDD)) (Nat.le_mul_of_pos_right _ hN)
      _ = (4 * (D' * D') + 5 * D') * N := by ring
      _ ≤ E * N := Nat.mul_le_mul_right N hE
  have hNC : N ≤ D * N := Nat.le_mul_of_pos_left _ hD
  rcases Relation.ReflTransGen.cases_head ht with rfl | ⟨s', hs', ht'⟩
  · omega
  · rcases hline _ _ hs'.2 with ⟨v, rfl⟩
    have hv := hlin N hN _ _ h1 h2 hs'.2
    have hle := pt_le l v
    have hall : ∃ u, t = pt l u ∧ u ≤ max v (4 * (D' * D') + 2 * D') ∧ Iter Prod.fst B t r := by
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

/-- A bound that covers what one more command or loop can do. -/
def grow (x : Nat) : Nat := 100 * (x + 1) ^ 5

/-- It is more than a cubic. -/
theorem grow_cubic (x : Nat) : 100 * (x * x * x) + 100 * (x * x) + 100 * x + 100 ≤ grow x := by
  unfold grow
  rw [show 100 * (x + 1) ^ 5 = 100 * (x * x * x) + 100 * (x * x) + 100 * x + 100 +
    (100 * x ^ 5 + 500 * x ^ 4 + 900 * x ^ 3 + 900 * x ^ 2 + 400 * x) by ring]
  exact Nat.le_add_right _ _

/-- It is more than a fifth power. -/
theorem grow_five (x : Nat) : x * (x * (x * (x * x))) ≤ grow x := by
  unfold grow
  rw [show 100 * (x + 1) ^ 5 = x * (x * (x * (x * x))) +
    (99 * x ^ 5 + 500 * x ^ 4 + 1000 * x ^ 3 + 1000 * x ^ 2 + 500 * x + 100) by ring]
  exact Nat.le_add_right _ _

/-- It grows with its argument. -/
theorem grow_monotone : Monotone grow := fun _ _ h =>
  Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.succ_le_succ h) 5)

/-- It is at least its argument. -/
theorem le_grow (x : Nat) : x ≤ grow x := by
  have := grow_cubic x
  omega

/-- More rounds of `grow` give more. -/
theorem iterate_grow {j k : Nat} (h : j ≤ k) (N : Nat) : grow^[j] N ≤ grow^[k] N :=
  Function.monotone_iterate_of_id_le le_grow h N

/-- All that is needed to know about a program: it is tame, linear, and pure or
    not. -/
structure Good (D N : Nat) (S : Rel Cells2) : Prop where
  /-- It is tame along the lines up to `N`. -/
  tame : Tame D N S
  /-- It is linear. -/
  lin : Lin D S
  /-- It is pure or fixes a cell. -/
  shape : Pure D S ∨ Cap D S

/-- A larger bound is a bound. -/
theorem lin_weaken {D E : Nat} {S : Rel Cells2} (h : Lin D S) (hDE : D ≤ E) : Lin E S :=
  fun N hN s q h1 h2 hq => (h N hN s q h1 h2 hq).imp
    (fun h => Nat.le_trans h (Nat.mul_le_mul_right N hDE))
    fun h => Nat.le_trans h (Nat.mul_le_mul_right N hDE)

/-- The same for all that is needed. -/
theorem good_weaken {D E N : Nat} {S : Rel Cells2} (h : Good D N S) (hDE : D ≤ E) :
    Good E N S where
  tame := fun l hl => tame1_sub hDE (fun _ _ _ => id) (h.tame l hl)
  lin := lin_weaken h.lin hDE
  shape := h.shape.imp
    (fun ⟨f, g, hf, hg, h⟩ => ⟨f, g, shift_weaken hf hDE, shift_weaken hg hDE, h⟩)
    fun ⟨c, hc, h⟩ => ⟨c, Nat.le_trans hc hDE, h⟩

/-- Composition. -/
theorem good_then {D D' N : Nat} {R S : Rel Cells2} (hR : Good D N R) (hS : Good D' D S)
    (hf : Functional S) (hD : 1 ≤ D) (hDD : D ≤ D') : Good (grow D') N (Then R S) := by
  have hg := grow_cubic D'
  have hmul : D' * D ≤ D' * D' := Nat.mul_le_mul_left D' hDD
  have hmul' : D * (D' + 1) ≤ D' * D' + D' := by
    calc D * (D' + 1) ≤ D' * (D' + 1) := Nat.mul_le_mul_right _ hDD
      _ = D' * D' + D' := by ring
  refine ⟨tame_then hR.tame hS.tame (fun q q' h1 h2 h => ?_) hf (by omega) (by omega) (by omega),
    fun N hN s q h1 h2 h => ?_, ?_⟩
  · have := hS.lin D hD q q' h1 h2 h
    omega
  · rcases h with ⟨_, h⟩ | ⟨t, ht, h⟩
    · cases h
    · have hb := hR.lin N hN s t h1 h2 ht
      have hle := hS.lin (D * N) (Nat.mul_pos hD hN) t q hb.1 hb.2 h
      rw [← Nat.mul_assoc] at hle
      have hfin : D' * D * N ≤ grow D' * N := Nat.mul_le_mul_right N (by omega)
      omega
  · have hsum : D' + D ≤ grow D' := by omega
    refine (?_ : Pure (D' + D) (Then R S) ∨ Cap (D' + D) (Then R S)).imp
      (fun ⟨f, g, hf, hg, h⟩ => ⟨f, g, shift_weaken hf hsum, shift_weaken hg hsum, h⟩)
      fun ⟨c, hc, h⟩ => ⟨c, Nat.le_trans hc hsum, h⟩
    rcases hS.shape with hS | hS
    · exact hR.shape.imp (fun hR => pure_then hR hS) fun hR => cap_then_pure hR hS
    · rcases cap_then (R := R) hS with ⟨c, hc, h⟩
      exact .inr ⟨c, by omega, h⟩

/-- Loops stay linear. -/
theorem stays_iter {D D' N : Nat} (hfun : Functional B) (hB : Good D N B) (hB' : Good D' D B)
    (hD : 1 ≤ D) (hDD : D ≤ D') : Stays (grow D') B := by
  have hg := grow_cubic D'
  have hweak : ∀ {E}, E ≤ grow D' → Stays E B → Stays (grow D') B := fun hE h N hN s r h1 h2 hr t
      ht =>
    (h N hN s r h1 h2 hr t ht).imp (fun h => Nat.le_trans h (Nat.mul_le_mul_right N hE))
      fun h => Nat.le_trans h (Nat.mul_le_mul_right N hE)
  rcases hB.shape with h | ⟨c, hc, h | h⟩
  · refine hweak ?_ (stays_pure h)
    have := Nat.mul_le_mul hDD hDD
    omega
  · exact stays_line (l := (false, c)) hfun hB'.tame hB.lin hc hD hDD (by omega)
      fun s q hq => ⟨q.2, Prod.ext (h s q hq) rfl⟩
  · exact stays_line (l := (true, c)) hfun hB'.tame hB.lin hc hD hDD (by omega)
      fun s q hq => ⟨q.1, Prod.ext rfl (h s q hq)⟩

/-- Loops. -/
theorem good_iter {D D' N : Nat} (hfun : Functional B) (hB : Good D N B) (hB' : Good D' D B)
    (hD : 1 ≤ D) (hN : N ≤ D) (hDD : D ≤ D') : Good (grow D') N (Iter Prod.fst B) := by
  refine ⟨tame_iter hB.tame hB.shape hN ?_, fun N hN s q h1 h2 hr =>
    stays_iter hfun hB hB' hD hDD N hN s _ h1 h2 hr q (iter_reach hr),
    .inr ⟨0, Nat.zero_le _, .inl fun _ _ => iter_zero⟩⟩
  refine Nat.le_trans ?_ (grow_monotone hDD)
  have hg := grow_cubic D
  unfold swapE
  rw [show (D + 1) * (8 * (D * D) + 8 * D + 2 + 1) + 1 =
    8 * (D * D * D) + 16 * (D * D) + 11 * D + 4 by ring]
  omega

/-- How often to apply `grow`. -/
def cost : Program → Nat
  | [] => 1
  | .loop b :: rest => 4 * cost b + cost rest + 4
  | _ :: rest => cost rest + 4

/-- The cost of a command. -/
theorem cost_cons {c : Instruction} (h : ∀ b, c ≠ .loop b) (rest : Program) :
    cost (c :: rest) = cost rest + 4 := by
  cases c with
  | loop b => exact absurd rfl (h b)
  | inc_ptr | dec_ptr | inc_val | dec_val | read | write => rw [cost]; exact nofun

/-- Commands. -/
theorem good_act (z : Bool) {c : Instruction} (hc : ∀ b, c ≠ .loop b) (N : Nat) :
    Good (grow N) N fun s r => r = act z c s := by
  have hg := grow_cubic N
  refine ⟨tame_act z hc (by omega), lin_weaken (D := 2) (fun N hN s q h1 h2 h => ?_) (by omega),
    ?_⟩
  · rcases s with ⟨x, y⟩
    cases c with
    | loop b => exact absurd rfl (hc b)
    | read =>
        cases z with
        | true => cases h; dsimp only at h1 h2 ⊢; omega
        | false => cases h
    | inc_ptr | dec_ptr | inc_val | dec_val | write => cases h; dsimp only at h1 h2 ⊢; omega
  · rcases act_shape z hc with ⟨f, g, hf, hg', h⟩ | h | h
    · exact .inl ⟨f, g, shift_weaken hf (by omega), shift_weaken hg' (by omega), h⟩
    · exact .inr ⟨0, Nat.zero_le _, .inl fun s q hq => by
        dsimp only at hq; rw [h s] at hq; cases hq; rfl⟩
    · exact .inr ⟨0, Nat.zero_le _, .inl fun s q hq => by
        dsimp only at hq; rw [h s] at hq; cases hq⟩

/-- Every program is tame and linear. -/
theorem good_sem (z : Bool) (p : Program) :
    ∀ N ≥ 1, Good (grow^[cost p] N) N (Sem Prod.fst (act z) p) := by
  have hle : ∀ k N, N ≤ grow^[k] N := fun k N => iterate_grow (Nat.zero_le k) N
  induction p using program_induct with
  | nil =>
      intro N hN
      rw [cost]
      have hg := grow_cubic N
      have hid : Shift N id := ⟨0, Nat.zero_le _, 0, Nat.zero_le _, fun _ => rfl⟩
      have hpure : Pure N (Sem Prod.fst (act z) []) :=
        ⟨id, id, hid, hid, .inl fun _ _ _ h => by rwa [Sem] at h⟩
      refine good_weaken (D := 2 * N + 1) ⟨tame_pure hpure (Nat.le_refl N) (Nat.le_refl _),
        lin_weaken (D := 1) (fun N _ s q h1 h2 h => ?_) (by omega), .inl ?_⟩
        (by change _ ≤ grow N; omega)
      · rw [Sem] at h
        cases h
        rw [Nat.one_mul]
        exact ⟨h1, h2⟩
      · rcases hpure with ⟨f, g, hf, hg, h⟩
        exact ⟨f, g, shift_weaken hf (by omega), shift_weaken hg (by omega), h⟩
  | cmd c rest hc ih =>
      intro N hN
      have h1 : 1 ≤ grow N := Nat.le_trans hN (le_grow N)
      rw [sem_cons hc, cost_cons hc]
      refine good_weaken (good_then (good_act z hc N) (ih (grow N) h1) (sem_functional _ _) h1
        (hle _ _)) ?_
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply' grow]
      exact iterate_grow (by omega) N
  | loop b rest hb ih =>
      intro N hN
      have h1 := Nat.le_trans hN (hle (cost b) N)
      have h2 := Nat.le_trans h1 (hle (cost b) _)
      have h3 := Nat.le_trans h2 (le_grow _)
      rw [Sem, cost]
      refine good_weaken (good_then (good_iter (sem_functional _ _) (hb N hN) (hb _ h1) h1
        (hle _ _) (hle _ _)) (ih _ h3) (sem_functional _ _) h3 (hle _ _)) ?_
      rw [← Function.iterate_succ_apply' grow, ← Function.iterate_add_apply,
        ← Function.iterate_succ_apply' grow, ← Function.iterate_add_apply]
      exact iterate_grow (by omega) N

/-- Every loop stays linear. -/
theorem stays_sem (z : Bool) (b : Program) :
    Stays (grow^[2 * cost b + 1] 1) (Sem Prod.fst (act z) b) := by
  have hle : ∀ k N, N ≤ grow^[k] N := fun k N => iterate_grow (Nat.zero_le k) N
  have h := stays_iter (sem_functional _ _) (good_sem z b 1 (Nat.le_refl 1))
    (good_sem z b _ (hle _ _)) (hle _ _) (hle _ _)
  rw [← Function.iterate_succ_apply' grow, ← Function.iterate_add_apply] at h
  rwa [show 2 * cost b + 1 = (cost b).succ + cost b by omega]

end TwoCells

end LeanBF
