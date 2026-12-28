/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Ring.TwoCells.Run
import Mathlib.Data.Nat.Find
import Mathlib.Data.Prod.Basic

/-!
# Programs on Two Cells Are Tame

A loop ends on a cell that holds zero. So after a loop the two cells hold one
number between them, and what comes next depends on that number alone. This file
shows how simple the dependence is: once the number is large, the result is
either the same every time, or grows with it (`tame_sem`).

The reason a loop keeps to this is `shape_sem`. The body of a loop either has no
loop in it, and then adds constants to the cells, or it has one. In that case one
of the two cells is the same after every round (`Cap`). If it is the current
cell, the loop stops after one round or never. If it is the other cell, that cell
is all that is left when the loop stops.

## Main definitions

* `pt`: A state with one cell fixed.
* `Tame1`: Constant or growing, from some number on.
* `Tame`: The same along every line of states.
* `Pure`: Each cell gets a growing function of one cell.
* `Cap`: One cell is always left the same.

## Theorems

* `tame1_sub`: Fewer results are as tame.
* `tame1_along`: Tame after growing is tame.
* `tame_then`: Composition is tame.
* `tame_pure`: Pure programs are tame.
* `pt_inj`: `pt` tells its numbers apart.
* `pure_then`: Composition keeps programs pure.
* `cap_then`: What comes first does not matter if the end fixes a cell.
* `cap_then_pure`: A pure program keeps a cell fixed.
* `act_shape`: Commands are pure, or give up.
* `iter_cap_zero`: Loops whose body leaves the current cell at zero.
* `iter_cap_pos`: Loops whose body leaves it at some other number.
* `iter_cap_snd`: Loops whose body fixes the other cell.
* `shape_sem`: Every program is pure or fixes a cell.
* `iter_zero`: A loop ends on zero.
* `iter_iterate`: A loop with a pure body iterates a function.
* `tame1_iterate`: An iterated growing function is tame.
* `tame1_countdown`: So is it when another one says when to stop.
* `iterate_swap`: Iterating a function that swaps the cells.
* `tame1_stop`: Loops that do not start.
* `tame_iter_straight`: Loops that end where they started.
* `tame_iter_swap`: Loops that end on the other cell.
* `tame_iter`: Loops are tame.
* `tame_sem`: Every program is tame.
-/

namespace LeanBF

namespace TwoCells

/-- The state with one cell at `l.2` and the other at `v`, which is the current
    one if `l.1` holds. -/
def pt : Bool × Nat → Nat → Cells2
  | (true, c), v => (v, c)
  | (false, c), v => (c, v)

/-- From some number on, the result is always the same, or it lies on one line
    and grows. -/
def Tame1 (R : Nat → Option Cells2 → Prop) : Prop :=
  ∃ K, (∃ q, ∀ w ≥ K, ∀ r, R w r → r = none ∨ r = some q) ∨
    ∃ l, (∀ w ≥ K, ∀ r, R w r → ∃ v, r = some (pt l v)) ∧
      ∀ w w' v v', K ≤ w → w ≤ w' → R w (some (pt l v)) → R w' (some (pt l v')) → v ≤ v'

/-- Tame along every line of states. -/
def Tame (S : Rel Cells2) : Prop := ∀ l, Tame1 fun w => S (pt l w)

/-- `pt` tells its numbers apart. -/
theorem pt_inj {l : Bool × Nat} {v v' : Nat} (h : pt l v = pt l v') : v = v' := by
  rcases l with ⟨_ | _, c⟩ <;> cases h <;> rfl

/-- Fewer results are as tame. -/
theorem tame1_sub {R R' : Nat → Option Cells2 → Prop} (K₀ : Nat)
    (h : ∀ w ≥ K₀, ∀ r, R' w r → R w r) (hR : Tame1 R) : Tame1 R' := by
  rcases hR with ⟨K, ⟨q, hq⟩ | ⟨l, hl, hmono⟩⟩
  · exact ⟨max K K₀, .inl ⟨q, fun w hw r hr => hq w (by omega) r (h w (by omega) r hr)⟩⟩
  · exact ⟨max K K₀, .inr ⟨l, fun w hw r hr => hl w (by omega) r (h w (by omega) r hr),
      fun w w' v v' hw hle hr hr' => hmono w w' v v' (by omega) hle (h w (by omega) _ hr)
        (h w' (by omega) _ hr')⟩⟩

/-- Tame after growing is tame. Either the numbers get large enough, or they
    stop growing. -/
theorem tame1_along {Q : Nat → Option Cells2 → Prop} (hQ : Tame1 Q)
    (hf : ∀ v r r', Q v r → Q v r' → r = r') {V : Nat → Nat → Prop} (K : Nat)
    (hV : ∀ w w' v v', K ≤ w → w ≤ w' → V w v → V w' v' → v ≤ v') :
    Tame1 fun w r => ∃ v, V w v ∧ Q v r := by
  rcases hQ with ⟨K', hQ⟩
  by_cases hbig : ∃ w v, K ≤ w ∧ V w v ∧ K' ≤ v
  · rcases hbig with ⟨w₀, v₀, hw₀, hv₀, hle₀⟩
    have hge : ∀ w ≥ w₀, ∀ v, V w v → K' ≤ v := fun w hw v hv =>
      Nat.le_trans hle₀ (hV w₀ w v₀ v hw₀ hw hv₀ hv)
    refine ⟨w₀, hQ.imp ?_ ?_⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, fun w hw r ⟨v, hv, hr⟩ => hq v (hge w hw v hv) r hr⟩
    · rintro ⟨l, hl, hmono⟩
      refine ⟨l, fun w hw r ⟨v, hv, hr⟩ => hl v (hge w hw v hv) r hr, ?_⟩
      rintro w w' a a' hw hle ⟨v, hv, hr⟩ ⟨v', hv', hr'⟩
      exact hmono v v' a a' (hge w hw v hv) (hV w w' v v' (by omega) hle hv hv') hr hr'
  · -- The numbers stay small, so there is a largest one, and it stays.
    by_cases hne : ∃ m w v, K ≤ w ∧ V w v ∧ v + m = K'
    · classical
      rcases Nat.find_spec hne with ⟨w₀, v₀, hw₀, hv₀, hsum⟩
      have heq : ∀ w ≥ w₀, ∀ v, V w v → v = v₀ := fun w hw v hv => by
        have hle := hV w₀ w v₀ v hw₀ hw hv₀ hv
        have hlt : v < K' := Nat.lt_of_not_le fun h => hbig ⟨w, v, by omega, hv, h⟩
        have hmin := Nat.find_min' hne ⟨w, v, by omega, hv, Nat.add_sub_cancel' (Nat.le_of_lt hlt)⟩
        omega
      refine ⟨w₀, .inl ?_⟩
      by_cases hq : ∃ q, Q v₀ (some q)
      · rcases hq with ⟨q, hq⟩
        refine ⟨q, fun w hw r ⟨v, hv, hr⟩ => .inr ?_⟩
        rw [heq w hw v hv] at hr
        exact hf _ _ _ hr hq
      · refine ⟨(0, 0), fun w hw r ⟨v, hv, hr⟩ => .inl ?_⟩
        rw [heq w hw v hv] at hr
        cases r with
        | none => rfl
        | some q => exact absurd ⟨q, hr⟩ hq
    · refine ⟨K, .inl ⟨(0, 0), fun w hw r ⟨v, hv, _⟩ => absurd ?_ hne⟩⟩
      have hlt : v < K' := Nat.lt_of_not_le fun h => hbig ⟨w, v, hw, hv, h⟩
      exact ⟨K' - v, w, v, hw, hv, by omega⟩

/-- Composition is tame. -/
theorem tame_then {R S : Rel Cells2} (hR : Tame R) (hS : Tame S) (hf : Functional S) :
    Tame (Then R S) := by
  intro l
  rcases hR l with ⟨K, ⟨q, hq⟩ | ⟨l', hl, hmono⟩⟩
  · refine ⟨K, .inl ?_⟩
    by_cases h : ∃ q', S q (some q')
    · rcases h with ⟨q', hq'⟩
      refine ⟨q', fun w hw r hr => ?_⟩
      rcases hr with ⟨_, rfl⟩ | ⟨t, ht, hr⟩
      · exact .inl rfl
      · rcases hq w hw _ ht with h | h <;> cases h
        exact .inr (hf _ _ _ hr hq')
    · refine ⟨(0, 0), fun w hw r hr => .inl ?_⟩
      rcases hr with ⟨_, rfl⟩ | ⟨t, ht, hr⟩
      · rfl
      · rcases hq w hw _ ht with h' | h' <;> cases h'
        cases r with
        | none => rfl
        | some q' => exact absurd ⟨q', hr⟩ h
  · refine tame1_sub K (fun w hw r hr => ?_) (tame1_along (hS l') (fun _ => hf _) K
      (V := fun w v => R (pt l w) (some (pt l' v))) hmono)
    rcases hr with ⟨hr, _⟩ | ⟨t, ht, hr⟩
    · rcases hl w hw _ hr with ⟨_, h⟩
      cases h
    · rcases hl w hw _ ht with ⟨v, h⟩
      cases h
      exact ⟨v, ht, hr⟩

/-- Each cell gets a growing function of one cell, which adds at most a
    constant. -/
def Pure (B : Rel Cells2) : Prop :=
  ∃ (f g : Nat → Nat) (L : Nat), Monotone f ∧ Monotone g ∧ (∀ v, f v ≤ v + L) ∧
    (∀ v, g v ≤ v + L) ∧ ((∀ x y r, B (x, y) r → r = some (f x, g y)) ∨
      ∀ x y r, B (x, y) r → r = some (f y, g x))

/-- One cell is always left the same. -/
def Cap (B : Rel Cells2) : Prop :=
  ∃ c, (∀ s q, B s (some q) → q.1 = c) ∨ ∀ s q, B s (some q) → q.2 = c

/-- Pure programs are tame. -/
theorem tame_pure {B : Rel Cells2} (h : Pure B) : Tame B := by
  rcases h with ⟨f, g, _, hf, hg, _, _, h | h⟩ <;> rintro ⟨_ | _, c⟩
  · refine ⟨0, .inr ⟨(false, f c), fun w _ r hr => ⟨g w, h _ _ _ hr⟩, ?_⟩⟩
    intro w w' v v' _ hle hr hr'
    cases h _ _ _ hr
    cases h _ _ _ hr'
    exact hg hle
  · refine ⟨0, .inr ⟨(true, g c), fun w _ r hr => ⟨f w, h _ _ _ hr⟩, ?_⟩⟩
    intro w w' v v' _ hle hr hr'
    cases h _ _ _ hr
    cases h _ _ _ hr'
    exact hf hle
  · refine ⟨0, .inr ⟨(true, g c), fun w _ r hr => ⟨f w, h _ _ _ hr⟩, ?_⟩⟩
    intro w w' v v' _ hle hr hr'
    cases h _ _ _ hr
    cases h _ _ _ hr'
    exact hf hle
  · refine ⟨0, .inr ⟨(false, f c), fun w _ r hr => ⟨g w, h _ _ _ hr⟩, ?_⟩⟩
    intro w w' v v' _ hle hr hr'
    cases h _ _ _ hr
    cases h _ _ _ hr'
    exact hg hle

/-- Composition keeps programs pure. -/
theorem pure_then {R S : Rel Cells2} (hR : Pure R) (hS : Pure S) : Pure (Then R S) := by
  rcases hR with ⟨f, g, L, hf, hg, hfL, hgL, hR⟩
  rcases hS with ⟨f', g', L', hf', hg', hfL', hgL', hS⟩
  have hbound : ∀ (a b : Nat → Nat), (∀ v, a v ≤ v + L') → (∀ v, b v ≤ v + L) →
      ∀ v, (a ∘ b) v ≤ v + (L + L') := fun a b ha hb v =>
    Nat.le_trans (ha (b v)) (by have := hb v; omega)
  have hnone : ∀ {x y}, ¬R (x, y) none := fun h => by
    rcases hR with hR | hR <;> cases hR _ _ _ h
  rcases hR with hR | hR <;> rcases hS with hS | hS
  · refine ⟨f' ∘ f, g' ∘ g, L + L', hf'.comp hf, hg'.comp hg, hbound _ _ hfL' hfL, hbound _ _ hgL'
    hgL,
      .inl ?_⟩
    rintro x y r (⟨h, _⟩ | ⟨t, h, hr⟩)
    · exact absurd h hnone
    · cases hR _ _ _ h; exact hS _ _ _ hr
  · refine ⟨f' ∘ g, g' ∘ f, L + L', hf'.comp hg, hg'.comp hf, hbound _ _ hfL' hgL, hbound _ _ hgL'
    hfL,
      .inr ?_⟩
    rintro x y r (⟨h, _⟩ | ⟨t, h, hr⟩)
    · exact absurd h hnone
    · cases hR _ _ _ h; exact hS _ _ _ hr
  · refine ⟨f' ∘ f, g' ∘ g, L + L', hf'.comp hf, hg'.comp hg, hbound _ _ hfL' hfL, hbound _ _ hgL'
    hgL,
      .inr ?_⟩
    rintro x y r (⟨h, _⟩ | ⟨t, h, hr⟩)
    · exact absurd h hnone
    · cases hR _ _ _ h; exact hS _ _ _ hr
  · refine ⟨f' ∘ g, g' ∘ f, L + L', hf'.comp hg, hg'.comp hf, hbound _ _ hfL' hgL, hbound _ _ hgL'
    hfL,
      .inl ?_⟩
    rintro x y r (⟨h, _⟩ | ⟨t, h, hr⟩)
    · exact absurd h hnone
    · cases hR _ _ _ h; exact hS _ _ _ hr

/-- A pure program keeps a cell fixed. -/
theorem cap_then_pure {R S : Rel Cells2} (hR : Cap R) (hS : Pure S) : Cap (Then R S) := by
  rcases hS with ⟨f, g, _, _, _, _, _, hS | hS⟩ <;> rcases hR with ⟨c, hR | hR⟩
  · refine ⟨f c, .inl ?_⟩
    rintro s q (⟨_, h⟩ | ⟨t, h, hr⟩)
    · cases h
    · cases hS _ _ _ hr; rw [← hR _ _ h]
  · refine ⟨g c, .inr ?_⟩
    rintro s q (⟨_, h⟩ | ⟨t, h, hr⟩)
    · cases h
    · cases hS _ _ _ hr; rw [← hR _ _ h]
  · refine ⟨g c, .inr ?_⟩
    rintro s q (⟨_, h⟩ | ⟨t, h, hr⟩)
    · cases h
    · cases hS _ _ _ hr; rw [← hR _ _ h]
  · refine ⟨f c, .inl ?_⟩
    rintro s q (⟨_, h⟩ | ⟨t, h, hr⟩)
    · cases h
    · cases hS _ _ _ hr; rw [← hR _ _ h]

/-- What comes first does not matter if the end fixes a cell. -/
theorem cap_then {R S : Rel Cells2} (hS : Cap S) : Cap (Then R S) := by
  rcases hS with ⟨c, hS⟩
  refine ⟨c, hS.imp ?_ ?_⟩ <;> rintro hS s q (⟨_, h⟩ | ⟨t, _, hr⟩)
  · cases h
  · exact hS _ _ hr
  · cases h
  · exact hS _ _ hr

/-- Commands are pure, or give up. -/
theorem act_shape (z : Bool) {c : Instruction} (hc : ∀ b, c ≠ .loop b) :
    Pure (fun s r => r = act z c s) ∨ ∀ s r, r = act z c s → r = none := by
  have hid : ∀ v : Nat, id v ≤ v + 1 := fun v => Nat.le_succ v
  have hsub : Monotone fun v : Nat => v - 1 := fun _ _ h => Nat.sub_le_sub_right h 1
  have hadd : Monotone fun v : Nat => v + 1 := fun _ _ h => Nat.succ_le_succ h
  cases c with
  | loop b => exact absurd rfl (hc b)
  | inc_ptr | dec_ptr =>
      exact .inl ⟨id, id, 1, monotone_id, monotone_id, hid, hid, .inr fun _ _ _ h => h⟩
  | inc_val =>
      exact .inl ⟨_, id, 1, hadd, monotone_id, fun _ => Nat.le_refl _, hid, .inl fun _ _ _ h => h⟩
  | dec_val =>
      exact .inl ⟨_, id, 1, hsub, monotone_id, fun v => (by omega : v - 1 ≤ v + 1), hid,
        .inl fun _ _ _ h => h⟩
  | write => exact .inl ⟨id, id, 1, monotone_id, monotone_id, hid, hid, .inl fun _ _ _ h => h⟩
  | read =>
      cases z with
      | true =>
          exact .inl ⟨fun _ => 0, id, 1, monotone_const, monotone_id, fun _ => Nat.zero_le _, hid,
            .inl fun _ _ _ h => h⟩
      | false => exact .inr fun _ _ h => h

variable {B : Rel Cells2}

/-- If the body always leaves the current cell at zero, a loop that starts is one
    round. -/
theorem iter_cap_zero (hB : ∀ s q, B s (some q) → q.1 = 0) {s : Cells2}
    {r : Option Cells2} (h : Iter Prod.fst B s r) (h0 : s.1 ≠ 0) : B s r := by
  cases h with
  | stop h => exact absurd h h0
  | quit _ h => exact h
  | next _ h hr =>
      cases hr with
      | stop => exact h
      | quit h' => exact absurd (hB _ _ h) h'
      | next h' => exact absurd (hB _ _ h) h'

/-- If the body always leaves the current cell at some other number, a loop that
    starts does not stop. It can only give up. -/
theorem iter_cap_pos {c : Nat} (hc : c ≠ 0) (hB : ∀ s q, B s (some q) → q.1 = c) {s : Cells2}
    {r : Option Cells2} (h : Iter Prod.fst B s r) (h0 : s.1 ≠ 0) : r = none := by
  induction h with
  | stop h => exact absurd h h0
  | quit => rfl
  | next _ h _ ih => exact ih (hB _ _ h ▸ hc)

/-- If the body always leaves the other cell at `c`, that is all that is left
    when the loop stops. -/
theorem iter_cap_snd {c : Nat} (hB : ∀ s q, B s (some q) → q.2 = c) {s : Cells2}
    {r : Option Cells2} (h : Iter Prod.fst B s r) (h0 : s.1 ≠ 0) : r = none ∨ r = some (0, c) := by
  induction h with
  | stop h => exact absurd h h0
  | quit => exact .inl rfl
  | @next _ t _ _ h hr ih =>
      by_cases ht : t.1 = 0
      · cases hr with
        | stop => exact .inr (congrArg some (Prod.ext ht (hB _ _ h)))
        | quit h' => exact absurd ht h'
        | next h' => exact absurd ht h'
      · exact ih ht

/-- A loop ends on zero. -/
theorem iter_zero {s q : Cells2} (h : Iter Prod.fst B s (some q)) : q.1 = 0 := by
  generalize hr : some q = r at h
  induction h with
  | stop h => cases hr; exact h
  | quit => cases hr
  | next _ _ _ ih => exact ih hr

/-- Every program is pure or fixes a cell. -/
theorem shape_sem (z : Bool) (p : Program) :
    Pure (Sem Prod.fst (act z) p) ∨ Cap (Sem Prod.fst (act z) p) := by
  induction p using program_induct with
  | nil =>
      refine .inl ⟨id, id, 0, monotone_id, monotone_id, fun _ => Nat.le_refl _,
        fun _ => Nat.le_refl _, .inl fun _ _ _ h => ?_⟩
      rwa [Sem] at h
  | cmd c rest hc ih =>
      rw [sem_cons hc]
      rcases ih with ih | ih
      · rcases act_shape z hc with h | h
        · exact .inl (pure_then h ih)
        · refine .inr (cap_then_pure ⟨0, .inl fun s q hq => ?_⟩ ih)
          cases h _ _ hq
      · exact .inr (cap_then ih)
  | loop b rest _ ih =>
      rw [Sem]
      exact .inr (ih.elim (cap_then_pure ⟨0, .inl fun _ _ => iter_zero⟩) cap_then)

/-- A loop with a pure body iterates a function. -/
theorem iter_iterate {T : Cells2 → Cells2} (hB : ∀ s r, B s r → r = some (T s)) {s : Cells2}
    {r : Option Cells2} (h : Iter Prod.fst B s r) :
    ∃ k, r = some (T^[k] s) ∧ (T^[k] s).1 = 0 ∧ ∀ j < k, (T^[j] s).1 ≠ 0 := by
  induction h with
  | stop h => exact ⟨0, rfl, h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | quit _ h => cases hB _ _ h
  | next h0 h _ ih =>
      cases hB _ _ h
      rcases ih with ⟨k, hr, hk, hlt⟩
      refine ⟨k + 1, hr, hk, fun j hj => ?_⟩
      cases j with
      | zero => exact h0
      | succ j => exact hlt j (by omega)

/-- An iterated growing function is tame. -/
theorem tame1_iterate {ψ : Nat → Nat} (hψ : Monotone ψ) (c : Nat) :
    Tame1 fun j r => r = some (0, ψ^[j] c) := by
  rcases Nat.le_total c (ψ c) with h | h
  · refine ⟨0, .inr ⟨(false, 0), fun w _ r hr => ⟨_, hr⟩, fun w w' v v' _ hle hr hr' => ?_⟩⟩
    cases hr
    cases hr'
    exact hψ.monotone_iterate_of_le_map h hle
  · classical
    have hex : ∃ v j, ψ^[j] c = v := ⟨c, 0, rfl⟩
    rcases Nat.find_spec hex with ⟨j₀, hj₀⟩
    refine ⟨j₀, .inl ⟨(0, ψ^[j₀] c), fun j hj r hr => .inr ?_⟩⟩
    have hle : ψ^[j] c ≤ ψ^[j₀] c := hψ.antitone_iterate_of_map_le h hj
    have hmin := Nat.find_min' hex ⟨j, rfl⟩
    rw [hr, show ψ^[j] c = ψ^[j₀] c by omega]

/-- So is it when another one, started at `w`, says when to stop. -/
theorem tame1_countdown {φ ψ : Nat → Nat} (hφ : Monotone φ) (hψ : Monotone ψ) (c : Nat) :
    Tame1 fun w r => ∃ j, (φ^[j] w = 0 ∧ ∀ i < j, φ^[i] w ≠ 0) ∧ r = some (0, ψ^[j] c) := by
  refine tame1_along (tame1_iterate hψ c) (fun _ _ _ h h' => h.trans h'.symm) 0
    (V := fun w j => φ^[j] w = 0 ∧ ∀ i < j, φ^[i] w ≠ 0) ?_
  intro w w' j j' _ hle hj hj'
  refine Nat.le_of_not_lt fun hlt => hj.2 j' hlt ?_
  have h := hφ.iterate j' hle
  rw [hj'.1] at h
  exact Nat.le_zero.mp h

/-- Iterating a function that swaps the cells. -/
theorem iterate_swap (f g : Nat → Nat) (x y : Nat) : ∀ j : Nat,
    (fun s : Cells2 => (f s.2, g s.1))^[2 * j] (x, y) = ((f ∘ g)^[j] x, (g ∘ f)^[j] y)
  | 0 => rfl
  | j + 1 => by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply', iterate_swap f g x y j, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      rfl

/-- Loops that do not start. -/
theorem tame1_stop (B : Rel Cells2) : Tame1 fun w => Iter Prod.fst B (0, w) := by
  have h : ∀ {w r}, Iter Prod.fst B (0, w) r → r = some (0, w) := fun h => by
    cases h with
    | stop => rfl
    | quit h => exact absurd rfl h
    | next h => exact absurd rfl h
  refine ⟨0, .inr ⟨(false, 0), fun w _ r hr => ⟨w, h hr⟩, fun w w' v v' _ hle hr hr' => ?_⟩⟩
  cases h hr
  cases h hr'
  exact hle

/-- Loops with a pure body that end where they started. -/
theorem tame_iter_straight {f g : Nat → Nat} (hf : Monotone f) (hg : Monotone g)
    (hB : ∀ x y r, B (x, y) r → r = some (f x, g y)) : Tame (Iter Prod.fst B) := by
  have hrun : ∀ {x y r}, Iter Prod.fst B (x, y) r →
      ∃ k, (f^[k] x = 0 ∧ ∀ j < k, f^[j] x ≠ 0) ∧ r = some (0, g^[k] y) := fun {x y r} h => by
    rcases iter_iterate (T := Prod.map f g) (fun s r h => hB s.1 s.2 r h) h with ⟨k, hr, h0, hlt⟩
    have hiter : ∀ j, (Prod.map f g)^[j] (x, y) = (f^[j] x, g^[j] y) := fun j => by
      rw [Prod.map_iterate]; rfl
    rw [hiter] at hr h0
    refine ⟨k, ⟨h0, fun j hj => ?_⟩, hr.trans ?_⟩
    · have h := hlt j hj
      rwa [hiter] at h
    · exact congrArg (fun a => some (a, g^[k] y)) h0
  rintro ⟨_ | _, c⟩
  · refine ⟨0, .inr ⟨(false, 0), fun w _ r hr => ?_, fun w w' v v' _ hle hr hr' => ?_⟩⟩
    · rcases hrun hr with ⟨k, _, h⟩
      exact ⟨_, h⟩
    · rcases hrun hr with ⟨k, hk, h⟩
      rcases hrun hr' with ⟨k', hk', h'⟩
      have heq : k = k' := by
        rcases Nat.lt_trichotomy k k' with hlt | heq | hlt
        · exact absurd hk.1 (hk'.2 k hlt)
        · exact heq
        · exact absurd hk'.1 (hk.2 k' hlt)
      cases heq
      cases h
      cases h'
      exact hg.iterate k hle
  · exact tame1_sub 0 (fun w _ r hr => hrun hr) (tame1_countdown hf hg c)

/-- Loops with a pure body that end on the other cell. -/
theorem tame_iter_swap (hfun : Functional B) {f g : Nat → Nat} (hf : Monotone f)
    (hg : Monotone g) (hB : ∀ x y r, B (x, y) r → r = some (f y, g x)) :
    Tame (Iter Prod.fst B) := by
  -- The number of rounds is even or odd, and each cell is tested every other time.
  have hrun : ∀ {x y r}, Iter Prod.fst B (x, y) r → ∃ j,
      ((f ∘ g)^[j] x = 0 ∧ r = some (0, (g ∘ f)^[j] y) ∧ (∀ i < j, (f ∘ g)^[i] x ≠ 0) ∧
        ∀ i < j, f ((g ∘ f)^[i] y) ≠ 0) ∨
      (f ((g ∘ f)^[j] y) = 0 ∧ r = some (0, g ((f ∘ g)^[j] x)) ∧
        (∀ i ≤ j, (f ∘ g)^[i] x ≠ 0) ∧ ∀ i < j, f ((g ∘ f)^[i] y) ≠ 0) := fun {x y r} h => by
    rcases iter_iterate (T := fun s : Cells2 => (f s.2, g s.1)) (fun s r h => hB s.1 s.2 r h) h
      with ⟨k, hr, h0, hlt⟩
    have heven : ∀ i, 2 * i < k → (f ∘ g)^[i] x ≠ 0 := fun i hi => by
      have h := hlt _ hi
      rwa [iterate_swap] at h
    have hodd : ∀ i, 2 * i + 1 < k → f ((g ∘ f)^[i] y) ≠ 0 := fun i hi => by
      have h := hlt _ hi
      rwa [Function.iterate_succ_apply', iterate_swap] at h
    rcases (⟨k / 2, by omega⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1) with ⟨j, rfl | rfl⟩
    · rw [iterate_swap] at hr h0
      refine ⟨j, .inl ⟨h0, hr.trans (congrArg (fun a => some (a, _)) h0),
        fun i hi => heven i (by omega), fun i hi => hodd i (by omega)⟩⟩
    · rw [Function.iterate_succ_apply', iterate_swap] at hr h0
      refine ⟨j, .inr ⟨h0, hr.trans (congrArg (fun a => some (a, _)) h0),
        fun i hi => heven i (by omega), fun i hi => hodd i (by omega)⟩⟩
  have hφ : Monotone (f ∘ g) := hf.comp hg
  have hψ : Monotone (g ∘ f) := hg.comp hf
  have hcur : ∀ c, Tame1 fun w => Iter Prod.fst B (w, c) := fun c => by
    by_cases h : ∃ j w, f ((g ∘ f)^[j] c) = 0 ∧ ∀ i ≤ j, (f ∘ g)^[i] w ≠ 0
    · -- Large numbers outlast the other cell, which stops the loop at a fixed time.
      classical
      rcases h with ⟨j₁, w₁, hj₁, hw₁⟩
      have hex : ∃ j, f ((g ∘ f)^[j] c) = 0 := ⟨j₁, hj₁⟩
      have hstop : ∀ w ≥ w₁, ∀ r, Iter Prod.fst B (w, c) r →
          r = some (0, g ((f ∘ g)^[Nat.find hex] w)) := fun w hw r hr => by
        have hlast : ∀ i ≤ Nat.find hex, (f ∘ g)^[i] w ≠ 0 := fun i hi h0 => by
          have hle := hφ.iterate i hw
          rw [h0] at hle
          exact hw₁ i (Nat.le_trans hi (Nat.find_min' hex hj₁)) (Nat.le_zero.mp hle)
        rcases hrun hr with ⟨j, ⟨h0, _, _, hodd⟩ | ⟨h0, h, _, hodd⟩⟩
        · refine absurd h0 (hlast j (Nat.le_of_not_lt fun hlt => ?_))
          exact hodd _ hlt (Nat.find_spec hex)
        · have hge := Nat.find_min' hex h0
          have heq : j = Nat.find hex := Nat.le_antisymm
            (Nat.le_of_not_lt fun hlt => hodd _ hlt (Nat.find_spec hex)) hge
          rw [h, heq]
      refine ⟨w₁, .inr ⟨(false, 0), fun w hw r hr => ⟨_, hstop w hw r hr⟩, ?_⟩⟩
      intro w w' v v' hw hle hr hr'
      cases hstop w hw _ hr
      cases hstop w' (Nat.le_trans hw hle) _ hr'
      exact hg (hφ.iterate _ hle)
    · refine tame1_sub 0 (fun w _ r hr => ?_) (tame1_countdown hφ hψ c)
      rcases hrun hr with ⟨j, ⟨h0, hr, hev, _⟩ | ⟨h0, _, hev, _⟩⟩
      · exact ⟨j, ⟨h0, hev⟩, hr⟩
      · exact absurd ⟨j, w, h0, hev⟩ h
  rintro ⟨_ | _, c⟩
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact tame1_stop B
    · refine tame1_sub 0 (fun w _ r hr => ?_) (tame1_along (hcur (g c))
        (fun _ => functional_iter hfun _) 0 (V := fun w v => v = f w)
        fun w w' v v' _ hle h h' => by rw [h, h']; exact hf hle)
      cases hr with
      | stop h => exact absurd h (Nat.ne_of_gt hc)
      | quit _ h => cases hB _ _ _ h
      | next _ h hr => cases hB _ _ _ h; exact ⟨_, rfl, hr⟩
  · exact hcur c

/-- Loops are tame. -/
theorem tame_iter (hfun : Functional B) (hB : Tame B) (hshape : Pure B ∨ Cap B) :
    Tame (Iter Prod.fst B) := by
  rcases hshape with ⟨f, g, _, hf, hg, _, _, h | h⟩ | ⟨c, hcap⟩
  · exact tame_iter_straight hf hg h
  · exact tame_iter_swap hfun hf hg h
  · -- Once the loop starts, it can be taken for one round, or ends the same way.
    have hstart : ∀ l K, (∀ w ≥ K, (pt l w).1 ≠ 0) →
        Tame1 fun w => Iter Prod.fst B (pt l w) := fun l K hne => by
      rcases hcap with hcap | hcap
      · by_cases hc : c = 0
        · cases hc
          exact tame1_sub K (fun w hw _ hr => iter_cap_zero hcap hr (hne w hw)) (hB l)
        · exact ⟨K, .inl ⟨(0, 0), fun w hw r hr => .inl (iter_cap_pos hc hcap hr (hne w hw))⟩⟩
      · exact ⟨K, .inl ⟨(0, c), fun w hw r hr => iter_cap_snd hcap hr (hne w hw)⟩⟩
    rintro ⟨_ | _, c'⟩
    · rcases Nat.eq_zero_or_pos c' with rfl | hc
      · exact tame1_stop B
      · exact hstart (false, c') 0 fun _ _ => Nat.ne_of_gt hc
    · exact hstart (true, c') 1 fun _ hw => Nat.ne_of_gt hw

/-- Every program on two cells is tame. -/
theorem tame_sem (z : Bool) (p : Program) : Tame (Sem Prod.fst (act z) p) := by
  induction p using program_induct with
  | nil =>
      refine tame_pure ⟨id, id, 0, monotone_id, monotone_id, fun _ => Nat.le_refl _,
        fun _ => Nat.le_refl _, .inl fun _ _ _ h => ?_⟩
      rwa [Sem] at h
  | cmd c rest hc ih =>
      rw [sem_cons hc]
      refine tame_then ?_ ih (sem_functional _ _)
      rcases act_shape z hc with h | h
      · exact tame_pure h
      · exact fun l => ⟨0, .inl ⟨(0, 0), fun w _ r hr => .inl (h _ _ hr)⟩⟩
  | loop b rest hb ih =>
      rw [Sem]
      exact tame_then (tame_iter (sem_functional _ _) hb (shape_sem z b)) ih (sem_functional _ _)

end TwoCells

end LeanBF
