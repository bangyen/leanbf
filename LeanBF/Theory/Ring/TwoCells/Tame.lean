/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Ring.TwoCells.Run
import Mathlib.Data.Nat.Find
import Mathlib.Data.Prod.Basic
import Mathlib.Tactic.Ring

/-!
# What Programs on Two Cells Do to Large Numbers

Fix one cell and let the other be large. Then a program does one of two things
(`Tame1`). Either the result is always the same, or one cell of it is fixed and
the other grows with the input, at least in proportion. What counts as large is
an explicit number, so all of this can be computed.

A loop leaves its cell at zero, so after a loop only one number is left. That
sorts programs into two kinds. A `Pure` program has no loop that matters, and
subtracts a constant from each cell and then adds one (`Shift`). Any other
program always leaves one of the cells the same (`Cap`).

## Main definitions

* `pt`: A state with one cell fixed.
* `Tame1`: What a program does to one large number.
* `Tame`: The same along every line of states.
* `Shift`: Subtract a constant and then add one.
* `Pure`: Each cell is shifted.
* `Cap`: One cell always ends the same.
* `swapE`: What the threshold becomes in a loop.

## Theorems

* `pt_inj`: `pt` tells its numbers apart.
* `tame1_sub`: Fewer results are as tame, and so is a higher threshold.
* `tame1_along`: Tame after growing is tame.
* `tame_then`: Composition is tame.
* `shift_monotone`: Shifts are monotone.
* `shift_near`: Shifts change a number by at most `L`.
* `shift_weaken`: A larger bound is a bound.
* `shift_comp`: Shifts compose.
* `shift_iterate`: Shifting `j` times takes away at most `j * L`.
* `exists_iterate_low`: If a growing function ever gets low enough from `c`, it does within `c`
  rounds.
* `le_slope`: Close below means in proportion.
* `tame_pure`: Pure programs are tame.
* `pure_then`: Composition keeps programs pure.
* `cap_then_pure`: A pure program keeps a cell fixed.
* `cap_then`: What comes first does not matter if the end fixes a cell.
* `act_shape`: Commands are pure, clear the current cell, or give up.
* `tame1_same`: The line of results `(0, w)`.
* `tame_act`: Commands are tame.
* `iter_cap_zero`: If the body always leaves the current cell at zero, a loop that starts is one
  round.
* `iter_cap_pos`: If the body always leaves the current cell at some other number, a loop that
  starts does not stop.
* `iter_cap_snd`: If the body always leaves the other cell at `c`, that is all that is left when
  the loop stops.
* `iter_zero`: A loop ends on zero.
* `iter_iterate`: A loop with a pure body iterates a function.
* `tame1_iterate`: An iterated shift is tame.
* `tame1_countdown`: So is it when another one, started at `w`, says when to stop.
* `iterate_swap`: Iterating a function that swaps the cells.
* `tame1_stop`: Loops that do not start.
* `tame_iter_straight`: Loops with a pure body that end where they started.
* `tame_iter_swap`: Loops with a pure body that end on the other cell.
* `tame_iter`: Loops are tame.
-/

namespace LeanBF

namespace TwoCells

/-- The state with one cell at `l.2` and the other at `v`, which is the current
    one if `l.1` holds. -/
def pt : Bool × Nat → Nat → Cells2
  | (true, c), v => (v, c)
  | (false, c), v => (c, v)

/-- From `D` on, the result is always the same, or it lies on one line and grows
    at least in proportion. -/
def Tame1 (D : Nat) (R : Nat → Option Cells2 → Prop) : Prop :=
  (∃ q : Cells2, q.1 ≤ D ∧ q.2 ≤ D ∧ ∀ w ≥ D, ∀ r, R w r → r = none ∨ r = some q) ∨
    ∃ l : Bool × Nat, l.2 ≤ D ∧
      (∀ w ≥ D, ∀ r, R w r → ∃ v, r = some (pt l v) ∧ w ≤ D * (v + 1)) ∧
      ∀ w w' v v', D ≤ w → w ≤ w' → R w (some (pt l v)) → R w' (some (pt l v')) → v ≤ v'

/-- Tame along every line of states with the fixed cell at most `N`. -/
def Tame (D N : Nat) (S : Rel Cells2) : Prop := ∀ l, l.2 ≤ N → Tame1 D fun w => S (pt l w)

/-- `pt` tells its numbers apart. -/
theorem pt_inj {l : Bool × Nat} {v v' : Nat} (h : pt l v = pt l v') : v = v' := by
  rcases l with ⟨_ | _, c⟩ <;> cases h <;> rfl

variable {D E N : Nat}

/-- Fewer results are as tame, and so is a higher threshold. -/
theorem tame1_sub {R R' : Nat → Option Cells2 → Prop} (hDE : D ≤ E)
    (h : ∀ w ≥ E, ∀ r, R' w r → R w r) (hR : Tame1 D R) : Tame1 E R' := by
  rcases hR with ⟨q, h1, h2, hq⟩ | ⟨l, h2, hl, hmono⟩
  · exact .inl ⟨q, Nat.le_trans h1 hDE, Nat.le_trans h2 hDE, fun w hw r hr =>
      hq w (Nat.le_trans hDE hw) r (h w hw r hr)⟩
  · refine .inr ⟨l, Nat.le_trans h2 hDE, fun w hw r hr => ?_, fun w w' v v' hw hle hr hr' =>
      hmono w w' v v' (Nat.le_trans hDE hw) hle (h w hw _ hr)
        (h w' (Nat.le_trans hw hle) _ hr')⟩
    rcases hl w (Nat.le_trans hDE hw) r (h w hw r hr) with ⟨v, hv, hle⟩
    exact ⟨v, hv, Nat.le_trans hle (Nat.mul_le_mul_right _ hDE)⟩

/-- Tame after growing is tame. -/
theorem tame1_along {Q : Nat → Option Cells2 → Prop} (hQ : Tame1 D Q) {V : Nat → Nat → Prop}
    {K G : Nat} (hV : ∀ w w' v v', K ≤ w → w ≤ w' → V w v → V w' v' → v ≤ v')
    (hG : ∀ w v, K ≤ w → V w v → w ≤ G * (v + 1)) (hK : K ≤ E) (hD : D ≤ E)
    (hE : G * (D + 1) + 1 ≤ E) : Tame1 E fun w r => ∃ v, V w v ∧ Q v r := by
  have hlarge : ∀ w ≥ E, ∀ v, V w v → D ≤ v := fun w hw v hv => by
    have h := hG w v (Nat.le_trans hK hw) hv
    have hlt : G * (D + 1) < G * (v + 1) := by omega
    exact Nat.le_of_succ_le_succ (Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hlt))
  rcases hQ with ⟨q, h1, h2, hq⟩ | ⟨l, h2, hl, hmono⟩
  · exact .inl ⟨q, Nat.le_trans h1 hD, Nat.le_trans h2 hD, fun w hw r ⟨v, hv, hr⟩ =>
      hq v (hlarge w hw v hv) r hr⟩
  · refine .inr ⟨l, Nat.le_trans h2 hD, ?_, ?_⟩
    · rintro w hw r ⟨v, hv, hr⟩
      rcases hl v (hlarge w hw v hv) r hr with ⟨u, hu, hle⟩
      refine ⟨u, hu, ?_⟩
      calc w ≤ G * (v + 1) := hG w v (Nat.le_trans hK hw) hv
        _ ≤ G * (D * (u + 1) + (u + 1)) := Nat.mul_le_mul_left G (by omega)
        _ = G * (D + 1) * (u + 1) := by ring
        _ ≤ E * (u + 1) := Nat.mul_le_mul_right _ (by omega)
    · rintro w w' a a' hw hle ⟨v, hv, hr⟩ ⟨v', hv', hr'⟩
      exact hmono v v' a a' (hlarge w hw v hv) (hV w w' v v' (Nat.le_trans hK hw) hle hv hv')
        hr hr'

/-- Composition is tame. -/
theorem tame_then {R S : Rel Cells2} {D' : Nat} (hR : Tame D N R) (hS : Tame D' D S)
    (hlin : ∀ q q' : Cells2, q.1 ≤ D → q.2 ≤ D → S q (some q') → q'.1 ≤ E ∧ q'.2 ≤ E)
    (hf : Functional S) (hD : D ≤ E) (hD' : D' ≤ E) (hE : D * (D' + 1) + 1 ≤ E) :
    Tame E N (Then R S) := by
  intro l hlN
  rcases hR l hlN with ⟨q, h1, h2, hq⟩ | ⟨l', h2, hl, hmono⟩
  · by_cases h : ∃ q', S q (some q')
    · rcases h with ⟨q', hq'⟩
      have hb := hlin q q' h1 h2 hq'
      refine .inl ⟨q', hb.1, hb.2, fun w hw r hr => ?_⟩
      rcases hr with ⟨_, rfl⟩ | ⟨t, ht, hr⟩
      · exact .inl rfl
      · rcases hq w (Nat.le_trans hD hw) _ ht with h | h <;> cases h
        exact .inr (hf _ _ _ hr hq')
    · refine .inl ⟨(0, 0), Nat.zero_le _, Nat.zero_le _, fun w hw r hr => .inl ?_⟩
      rcases hr with ⟨_, rfl⟩ | ⟨t, ht, hr⟩
      · rfl
      · rcases hq w (Nat.le_trans hD hw) _ ht with h' | h' <;> cases h'
        cases r with
        | none => rfl
        | some q' => exact absurd ⟨q', hr⟩ h
  · refine tame1_sub (Nat.le_refl E) (fun w hw r hr => ?_) (tame1_along (hS l' h2)
      (V := fun w v => R (pt l w) (some (pt l' v))) hmono (fun w v hw hv => ?_) hD hD' hE)
    · rcases hr with ⟨hr, _⟩ | ⟨t, ht, hr⟩
      · rcases hl w (Nat.le_trans hD hw) _ hr with ⟨_, h, _⟩
        cases h
      · rcases hl w (Nat.le_trans hD hw) _ ht with ⟨v, h, _⟩
        cases h
        exact ⟨v, ht, hr⟩
    · rcases hl w hw _ hv with ⟨v', h, hle⟩
      rwa [pt_inj (Option.some.inj h)]

/-- Subtract a constant and then add one, both at most `L`. -/
def Shift (L : Nat) (f : Nat → Nat) : Prop := ∃ a ≤ L, ∃ b ≤ L, ∀ v, f v = v - a + b

section Shift

variable {L L' : Nat} {f g : Nat → Nat}

/-- Shifts are monotone. -/
theorem shift_monotone (h : Shift L f) : Monotone f := by
  rcases h with ⟨a, _, b, _, h⟩
  intro v w hle
  rw [h, h]
  omega

/-- Shifts change a number by at most `L`. -/
theorem shift_near (h : Shift L f) (v : Nat) : f v ≤ v + L ∧ v ≤ f v + L := by
  rcases h with ⟨a, ha, b, hb, h⟩
  rw [h]
  omega

/-- A larger bound is a bound. -/
theorem shift_weaken (h : Shift L f) (hle : L ≤ L') : Shift L' f := by
  rcases h with ⟨a, ha, b, hb, h⟩
  exact ⟨a, Nat.le_trans ha hle, b, Nat.le_trans hb hle, h⟩

/-- Shifts compose. -/
theorem shift_comp (hf : Shift L f) (hg : Shift L' g) : Shift (L + L') (f ∘ g) := by
  rcases hf with ⟨a, ha, b, hb, hf⟩
  rcases hg with ⟨a', ha', b', hb', hg⟩
  rcases Nat.le_total a b' with h | h
  · exact ⟨a', by omega, b' - a + b, by omega, fun v => by
      change f (g v) = _; rw [hf, hg]; omega⟩
  · exact ⟨a' + (a - b'), by omega, b, by omega, fun v => by
      change f (g v) = _; rw [hf, hg]; omega⟩

/-- Shifting `j` times takes away at most `j * L`. -/
theorem shift_iterate (h : Shift L f) (v : Nat) : ∀ j, v ≤ f^[j] v + j * L
  | 0 => Nat.le_add_right v _
  | j + 1 => by
      have h1 := shift_iterate h v j
      have h2 := (shift_near h (f^[j] v)).2
      rw [Function.iterate_succ_apply', Nat.succ_mul]
      omega

end Shift

/-- If a growing function ever gets low enough from `c`, it does within `c`
    rounds. -/
theorem exists_iterate_low {φ : Nat → Nat} (hφ : Monotone φ) {P : Nat → Prop}
    (hP : ∀ v w, v ≤ w → P w → P v) : ∀ (c i : Nat), P (φ^[i] c) → ∃ j ≤ c, P (φ^[j] c) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
      intro i hi
      by_cases hle : c ≤ φ c
      · have h : φ^[0] c ≤ φ^[i] c := hφ.monotone_iterate_of_le_map hle (Nat.zero_le i)
        exact ⟨0, Nat.zero_le _, hP _ _ h hi⟩
      · cases i with
        | zero => exact ⟨0, Nat.zero_le _, hi⟩
        | succ i =>
            rcases ih (φ c) (Nat.lt_of_not_le hle) i hi with ⟨j, hj, h⟩
            exact ⟨j + 1, by omega, h⟩

/-- Each cell is shifted. -/
def Pure (L : Nat) (B : Rel Cells2) : Prop :=
  ∃ f g : Nat → Nat, Shift L f ∧ Shift L g ∧ ((∀ x y r, B (x, y) r → r = some (f x, g y)) ∨
    ∀ x y r, B (x, y) r → r = some (f y, g x))

/-- One cell always ends the same. -/
def Cap (L : Nat) (B : Rel Cells2) : Prop :=
  ∃ c ≤ L, (∀ s q, B s (some q) → q.1 = c) ∨ ∀ s q, B s (some q) → q.2 = c

/-- Close below means in proportion. -/
theorem le_slope {v w : Nat} (h : w ≤ v + D) (hE : D + 1 ≤ E) : w ≤ E * (v + 1) :=
  calc w ≤ v + D := h
    _ ≤ (D + 1) * (v + 1) := by
      rw [show (D + 1) * (v + 1) = v + D + (D * v + 1) by ring]; exact Nat.le_add_right _ _
    _ ≤ E * (v + 1) := Nat.mul_le_mul_right _ hE

/-- Pure programs are tame. -/
theorem tame_pure {B : Rel Cells2} (h : Pure D B) (hN : N ≤ D) (hE : 2 * D + 1 ≤ E) :
    Tame E N B := by
  have hline : ∀ (l : Bool × Nat) (R : Nat → Option Cells2 → Prop) (f : Nat → Nat), Shift D f →
      l.2 ≤ E → (∀ w r, R w r → r = some (pt l (f w))) → Tame1 E R := by
    intro l R f hf hl hR
    refine .inr ⟨l, hl, fun w _ r hr => ⟨f w, hR w r hr, le_slope (shift_near hf w).2 (by omega)⟩,
      fun w w' v v' _ hle hr hr' => ?_⟩
    rw [pt_inj (Option.some.inj (hR _ _ hr)), pt_inj (Option.some.inj (hR _ _ hr'))]
    exact shift_monotone hf hle
  have hle : ∀ (f : Nat → Nat) (c : Nat), Shift D f → c ≤ N → f c ≤ E := fun f c hf hc => by
    have := (shift_near hf c).1
    omega
  rcases h with ⟨f, g, hf, hg, h | h⟩ <;> rintro ⟨_ | _, c⟩ hc
  · exact hline (false, f c) _ g hg (hle f c hf hc) fun w r hr => h _ _ _ hr
  · exact hline (true, g c) _ f hf (hle g c hg hc) fun w r hr => h _ _ _ hr
  · exact hline (true, g c) _ f hf (hle g c hg hc) fun w r hr => h _ _ _ hr
  · exact hline (false, f c) _ g hg (hle f c hf hc) fun w r hr => h _ _ _ hr

/-- Composition keeps programs pure. -/
theorem pure_then {R S : Rel Cells2} {L L' : Nat} (hR : Pure L R) (hS : Pure L' S) :
    Pure (L' + L) (Then R S) := by
  rcases hR with ⟨f, g, hf, hg, hR⟩
  rcases hS with ⟨f', g', hf', hg', hS⟩
  have hnone : ∀ {x y}, ¬R (x, y) none := fun h => by
    rcases hR with hR | hR <;> cases hR _ _ _ h
  rcases hR with hR | hR <;> rcases hS with hS | hS
  · refine ⟨f' ∘ f, g' ∘ g, shift_comp hf' hf, shift_comp hg' hg, .inl ?_⟩
    rintro x y r (⟨h, _⟩ | ⟨t, h, hr⟩)
    · exact absurd h hnone
    · cases hR _ _ _ h; exact hS _ _ _ hr
  · refine ⟨f' ∘ g, g' ∘ f, shift_comp hf' hg, shift_comp hg' hf, .inr ?_⟩
    rintro x y r (⟨h, _⟩ | ⟨t, h, hr⟩)
    · exact absurd h hnone
    · cases hR _ _ _ h; exact hS _ _ _ hr
  · refine ⟨f' ∘ f, g' ∘ g, shift_comp hf' hf, shift_comp hg' hg, .inr ?_⟩
    rintro x y r (⟨h, _⟩ | ⟨t, h, hr⟩)
    · exact absurd h hnone
    · cases hR _ _ _ h; exact hS _ _ _ hr
  · refine ⟨f' ∘ g, g' ∘ f, shift_comp hf' hg, shift_comp hg' hf, .inl ?_⟩
    rintro x y r (⟨h, _⟩ | ⟨t, h, hr⟩)
    · exact absurd h hnone
    · cases hR _ _ _ h; exact hS _ _ _ hr

/-- A pure program keeps a cell fixed. -/
theorem cap_then_pure {R S : Rel Cells2} {L L' : Nat} (hR : Cap L R) (hS : Pure L' S) :
    Cap (L' + L) (Then R S) := by
  have hle : ∀ (f : Nat → Nat) (c : Nat), Shift L' f → c ≤ L → f c ≤ L' + L := fun f c hf hc => by
    have := (shift_near hf c).1
    omega
  rcases hS with ⟨f, g, hf, hg, hS | hS⟩ <;> rcases hR with ⟨c, hc, hR | hR⟩
  · refine ⟨f c, hle f c hf hc, .inl ?_⟩
    rintro s q (⟨_, h⟩ | ⟨t, h, hr⟩)
    · cases h
    · cases hS _ _ _ hr; rw [← hR _ _ h]
  · refine ⟨g c, hle g c hg hc, .inr ?_⟩
    rintro s q (⟨_, h⟩ | ⟨t, h, hr⟩)
    · cases h
    · cases hS _ _ _ hr; rw [← hR _ _ h]
  · refine ⟨g c, hle g c hg hc, .inr ?_⟩
    rintro s q (⟨_, h⟩ | ⟨t, h, hr⟩)
    · cases h
    · cases hS _ _ _ hr; rw [← hR _ _ h]
  · refine ⟨f c, hle f c hf hc, .inl ?_⟩
    rintro s q (⟨_, h⟩ | ⟨t, h, hr⟩)
    · cases h
    · cases hS _ _ _ hr; rw [← hR _ _ h]

/-- What comes first does not matter if the end fixes a cell. -/
theorem cap_then {R S : Rel Cells2} {L : Nat} (hS : Cap L S) : Cap L (Then R S) := by
  rcases hS with ⟨c, hc, hS⟩
  refine ⟨c, hc, hS.imp ?_ ?_⟩ <;> rintro hS s q (⟨_, h⟩ | ⟨t, _, hr⟩)
  · cases h
  · exact hS _ _ hr
  · cases h
  · exact hS _ _ hr

/-- Commands are pure, clear the current cell, or give up. -/
theorem act_shape (z : Bool) {c : Instruction} (hc : ∀ b, c ≠ .loop b) :
    Pure 1 (fun s r => r = act z c s) ∨ (∀ s, act z c s = some (0, s.2)) ∨
      ∀ s, act z c s = none := by
  have hid : Shift 1 id := ⟨0, Nat.zero_le _, 0, Nat.zero_le _, fun _ => rfl⟩
  cases c with
  | loop b => exact absurd rfl (hc b)
  | inc_ptr | dec_ptr => exact .inl ⟨id, id, hid, hid, .inr fun _ _ _ h => h⟩
  | write => exact .inl ⟨id, id, hid, hid, .inl fun _ _ _ h => h⟩
  | inc_val =>
      exact .inl ⟨fun v => v + 1, id, ⟨0, Nat.zero_le _, 1, Nat.le_refl _, fun _ => rfl⟩, hid,
        .inl fun _ _ _ h => h⟩
  | dec_val =>
      exact .inl ⟨fun v => v - 1, id, ⟨1, Nat.le_refl _, 0, Nat.zero_le _, fun _ => rfl⟩, hid,
        .inl fun _ _ _ h => h⟩
  | read =>
      cases z with
      | true => exact .inr (.inl fun _ => rfl)
      | false => exact .inr (.inr fun _ => rfl)

/-- The line of results `(0, w)`. -/
theorem tame1_same {R : Nat → Option Cells2 → Prop} (hE : 1 ≤ E)
    (h : ∀ w r, R w r → r = some (0, w)) : Tame1 E R := by
  refine .inr ⟨(false, 0), Nat.zero_le _, fun w _ r hr => ⟨w, h w r hr, ?_⟩,
    fun w w' v v' _ hle hr hr' => ?_⟩
  · exact le_slope (Nat.le_refl w) hE
  · cases h _ _ hr
    cases h _ _ hr'
    exact hle

/-- Commands are tame. -/
theorem tame_act (z : Bool) {c : Instruction} (hc : ∀ b, c ≠ .loop b) (hE : 2 * N + 3 ≤ E) :
    Tame E N fun s r => r = act z c s := by
  rcases act_shape z hc with ⟨f, g, hf, hg, h⟩ | h | h
  · exact tame_pure (D := N + 1) ⟨f, g, shift_weaken hf (by omega), shift_weaken hg (by omega), h⟩
      (by omega) (by omega)
  · rintro ⟨_ | _, c'⟩ hc'
    · exact tame1_same (by omega) fun w r hr => hr.trans (h _)
    · exact .inl ⟨(0, c'), Nat.zero_le _, Nat.le_trans hc' (by omega), fun w _ r hr =>
        .inr (hr.trans (h _))⟩
  · exact fun l _ => .inl ⟨(0, 0), Nat.zero_le _, Nat.zero_le _, fun w _ r hr =>
      .inl (hr.trans (h _))⟩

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

/-- An iterated shift is tame. -/
theorem tame1_iterate {ψ : Nat → Nat} (hψ : Shift D ψ) {c : Nat} (hE : c + D + 1 ≤ E) :
    Tame1 E fun j r => r = some (0, ψ^[j] c) := by
  have hmono := shift_monotone hψ
  rcases hψ with ⟨a, _, b, hb, h⟩
  rcases Nat.lt_or_ge a b with hab | hab
  · -- Every round adds something.
    have hgrow : ∀ j, j ≤ ψ^[j] c := fun j => by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih => rw [Function.iterate_succ_apply', h]; omega
    refine .inr ⟨(false, 0), Nat.zero_le _, fun w _ r hr => ⟨_, hr,
      le_slope (D := 0) (hgrow w) (by omega)⟩,
      fun w w' v v' _ hle hr hr' => ?_⟩
    cases hr
    cases hr'
    exact hmono.monotone_iterate_of_le_map (by rw [h]; omega) hle
  · -- After `c + 1` rounds nothing changes.
    have hfix : ∀ j c, c < j → ψ (ψ^[j] c) = ψ^[j] c := by
      intro j
      induction j with
      | zero => exact fun c hc => absurd hc (Nat.not_lt_zero _)
      | succ j ih =>
          intro c hc
          rw [Function.iterate_succ_apply]
          by_cases hlt : ψ c < c
          · exact ih _ (by omega)
          · have hψc : ψ (ψ c) = ψ c := by rw [h c] at hlt ⊢; rw [h]; omega
            rw [Function.iterate_fixed hψc j]
            exact hψc
    have hle : ∀ j, ψ^[j] c ≤ c + D := fun j => by
      induction j with
      | zero => exact Nat.le_add_right _ _
      | succ j ih => rw [Function.iterate_succ_apply', h]; omega
    have hsame : ∀ j ≥ c + 1, ψ^[j] c = ψ^[c + 1] c := fun j hj => by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih => rw [Function.iterate_succ_apply', hfix j c hj, ih]
    refine .inl ⟨(0, ψ^[c + 1] c), Nat.zero_le _, Nat.le_trans (hle _) (by omega),
      fun w hw r hr => .inr ?_⟩
    rw [hr, hsame w (by omega)]

/-- So is it when another one, started at `w`, says when to stop. -/
theorem tame1_countdown {φ ψ : Nat → Nat} (hφ : Shift D φ) (hψ : Shift D ψ) {c : Nat}
    (hE : D * (c + D + 1 + 1) + (c + D + 1) + 1 ≤ E) :
    Tame1 E fun w r => ∃ j, (φ^[j] w = 0 ∧ ∀ i < j, φ^[i] w ≠ 0) ∧ r = some (0, ψ^[j] c) := by
  refine tame1_along (tame1_iterate hψ (Nat.le_refl _)) (K := 0) (G := D)
    (V := fun w j => φ^[j] w = 0 ∧ ∀ i < j, φ^[i] w ≠ 0) ?_ ?_ (Nat.zero_le _) (by omega) (by omega)
  · intro w w' j j' _ hle hj hj'
    refine Nat.le_of_not_lt fun hlt => hj.2 j' hlt ?_
    have h := (shift_monotone hφ).iterate j' hle
    rw [hj'.1] at h
    exact Nat.le_zero.mp h
  · intro w j _ hj
    have h := shift_iterate hφ w j
    rw [hj.1, Nat.zero_add] at h
    rw [Nat.mul_succ, Nat.mul_comm]
    omega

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
theorem tame1_stop (B : Rel Cells2) (hE : 1 ≤ E) : Tame1 E fun w => Iter Prod.fst B (0, w) :=
  tame1_same hE fun _ _ h => by
    cases h with
    | stop => rfl
    | quit h => exact absurd rfl h
    | next h => exact absurd rfl h

/-- Loops with a pure body that end where they started. -/
theorem tame_iter_straight {f g : Nat → Nat} (hf : Shift D f) (hg : Shift D g)
    (hB : ∀ x y r, B (x, y) r → r = some (f x, g y)) (hN : N ≤ D)
    (hE : 2 * (D * D) + 4 * D + 2 ≤ E) : Tame E N (Iter Prod.fst B) := by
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
  rintro ⟨_ | _, c⟩ hc
  · refine .inr ⟨(false, 0), Nat.zero_le _, fun w _ r hr => ?_, fun w w' v v' _ hle hr hr' => ?_⟩
    · rcases hrun hr with ⟨k, hk, h⟩
      refine ⟨_, h, le_slope (D := D * D) ?_ (by omega)⟩
      rcases exists_iterate_low (shift_monotone hf) (P := (· = 0))
        (fun v w hle h => Nat.le_zero.mp (h ▸ hle)) c k hk.1 with ⟨j, hj, h0⟩
      have hkc : k ≤ D := Nat.le_trans
        (Nat.le_trans (Nat.le_of_not_lt fun hlt => hk.2 j hlt h0) hj) (Nat.le_trans hc hN)
      exact Nat.le_trans (shift_iterate hg w k)
        (Nat.add_le_add_left (Nat.mul_le_mul_right D hkc) _)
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
      exact (shift_monotone hg).iterate k hle
  · refine tame1_sub (Nat.le_refl E) (fun w _ r hr => hrun hr) (tame1_countdown hf hg (c := c) ?_)
    have hcD : D * (c + D + 1 + 1) ≤ D * (2 * D + 2) :=
      Nat.mul_le_mul_left D (by have := Nat.le_trans hc hN; omega)
    rw [show D * (2 * D + 2) = 2 * (D * D) + 2 * D by ring] at hcD
    have := Nat.le_trans hc hN
    dsimp only at this
    omega

/-- What the threshold becomes in a loop. -/
def swapE (D : Nat) : Nat := 8 * (D * D) + 8 * D + 2

/-- Loops with a pure body that end on the other cell. -/
theorem tame_iter_swap {f g : Nat → Nat} (hf : Shift D f)
    (hg : Shift D g) (hB : ∀ x y r, B (x, y) r → r = some (f y, g x)) (hN : N ≤ D)
    (hE : (D + 1) * (swapE D + 1) + 1 ≤ E) : Tame E N (Iter Prod.fst B) := by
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
  have hφ : Shift (D + D) (f ∘ g) := shift_comp hf hg
  have hψ : Shift (D + D) (g ∘ f) := shift_comp hg hf
  have hcur : ∀ c ≤ 2 * D, Tame1 (swapE D) fun w => Iter Prod.fst B (w, c) := fun c hc => by
    have hmul : c * (D + D) ≤ 4 * (D * D) := by
      calc c * (D + D) ≤ 2 * D * (D + D) := Nat.mul_le_mul_right _ hc
        _ = 4 * (D * D) := by ring
    by_cases h : ∃ j w, f ((g ∘ f)^[j] c) = 0 ∧ ∀ i ≤ j, (f ∘ g)^[i] w ≠ 0
    · -- Large numbers outlast the other cell, which stops the loop at a fixed time.
      classical
      rcases h with ⟨j₁, _, hj₁, _⟩
      rcases exists_iterate_low (shift_monotone hψ) (P := fun v => f v = 0)
        (fun v w hle h => Nat.le_zero.mp (h ▸ shift_monotone hf hle)) c j₁ hj₁ with ⟨j₂, hj₂, h₂⟩
      have hex : ∃ j, f ((g ∘ f)^[j] c) = 0 := ⟨j₂, h₂⟩
      have hfind : Nat.find hex * (D + D) ≤ 4 * (D * D) := Nat.le_trans
        (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.find_min' hex h₂) hj₂)) hmul
      have hstop : ∀ w ≥ swapE D, ∀ r, Iter Prod.fst B (w, c) r →
          r = some (0, g ((f ∘ g)^[Nat.find hex] w)) := fun w hw r hr => by
        have hlast : ∀ i ≤ Nat.find hex, (f ∘ g)^[i] w ≠ 0 := fun i hi h0 => by
          have hle := shift_iterate hφ w i
          have hi' := Nat.le_trans (Nat.mul_le_mul_right (D + D) hi) hfind
          unfold swapE at hw
          omega
        rcases hrun hr with ⟨j, ⟨h0, _, _, hodd⟩ | ⟨h0, h, _, hodd⟩⟩
        · refine absurd h0 (hlast j (Nat.le_of_not_lt fun hlt => ?_))
          exact hodd _ hlt (Nat.find_spec hex)
        · have hge := Nat.find_min' hex h0
          have heq : j = Nat.find hex := Nat.le_antisymm
            (Nat.le_of_not_lt fun hlt => hodd _ hlt (Nat.find_spec hex)) hge
          rw [h, heq]
      refine .inr ⟨(false, 0), Nat.zero_le _, fun w hw r hr => ⟨_, hstop w hw r hr,
        le_slope (D := 4 * (D * D) + D) ?_ (by unfold swapE; omega)⟩, ?_⟩
      · have h1 := shift_iterate hφ w (Nat.find hex)
        have h2 := (shift_near hg ((f ∘ g)^[Nat.find hex] w)).2
        omega
      · intro w w' v v' hw hle hr hr'
        cases hstop w hw _ hr
        cases hstop w' (Nat.le_trans hw hle) _ hr'
        exact shift_monotone hg ((shift_monotone hφ).iterate _ hle)
    · refine tame1_sub (Nat.le_refl _) (fun w _ r hr => ?_) (tame1_countdown hφ hψ (c := c) ?_)
      · rcases hrun hr with ⟨j, ⟨h0, hr, hev, _⟩ | ⟨h0, _, hev, _⟩⟩
        · exact ⟨j, ⟨h0, hev⟩, hr⟩
        · exact absurd ⟨j, w, h0, hev⟩ h
      · have hle : (D + D) * (c + (D + D) + 1 + 1) ≤ (D + D) * (4 * D + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [show (D + D) * (4 * D + 2) = 8 * (D * D) + 4 * D by ring] at hle
        unfold swapE
        omega
  have hswap : swapE D + 1 ≤ (D + 1) * (swapE D + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos D)
  rintro ⟨_ | _, c⟩ hc
  · rcases Nat.eq_zero_or_pos c with rfl | hc0
    · exact tame1_stop B (by omega)
    · have hgc : g c ≤ 2 * D := by
        have h1 := (shift_near hg c).1
        have h2 := Nat.le_trans hc hN
        dsimp only at h2
        omega
      refine tame1_sub (Nat.le_refl E) (fun w _ r hr => ?_) (tame1_along (hcur (g c) hgc)
        (V := fun w v => v = f w) (K := 0) (G := D + 1)
        (fun w w' v v' _ hle h h' => by rw [h, h']; exact shift_monotone hf hle)
        (fun w v _ h => by rw [h]; exact le_slope (shift_near hf w).2 (Nat.le_refl _))
        (Nat.zero_le _) (by omega) hE)
      cases hr with
      | stop h => exact absurd h (Nat.ne_of_gt hc0)
      | quit _ h => cases hB _ _ _ h
      | next _ h hr => cases hB _ _ _ h; exact ⟨_, rfl, hr⟩
  · exact tame1_sub (by omega) (fun _ _ _ => id) (hcur c (by
      have h2 := Nat.le_trans hc hN
      dsimp only at h2
      omega))

/-- Loops are tame. -/
theorem tame_iter (hB : Tame D N B) (hshape : Pure D B ∨ Cap D B)
    (hN : N ≤ D) (hE : (D + 1) * (swapE D + 1) + 1 ≤ E) :
    Tame E N (Iter Prod.fst B) := by
  have hswap : swapE D + 1 ≤ (D + 1) * (swapE D + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos D)
  have hsq : swapE D = 8 * (D * D) + 8 * D + 2 := rfl
  rcases hshape with ⟨f, g, hf, hg, h | h⟩ | ⟨c, hcD, hcap⟩
  · exact tame_iter_straight hf hg h hN (by omega)
  · exact tame_iter_swap hf hg h hN hE
  · -- Once the loop starts, it can be taken for one round, or ends the same way.
    have hstart : ∀ l, l.2 ≤ N → (∀ w ≥ 1, (pt l w).1 ≠ 0) →
        Tame1 E fun w => Iter Prod.fst B (pt l w) := fun l hl hne => by
      rcases hcap with hcap | hcap
      · by_cases hc : c = 0
        · cases hc
          exact tame1_sub (by omega) (fun w hw _ hr =>
            iter_cap_zero hcap hr (hne w (by omega))) (hB l hl)
        · exact .inl ⟨(0, 0), Nat.zero_le _, Nat.zero_le _, fun w hw r hr =>
            .inl (iter_cap_pos hc hcap hr (hne w (by omega)))⟩
      · exact .inl ⟨(0, c), Nat.zero_le _, (by omega : c ≤ E), fun w hw r hr =>
          iter_cap_snd hcap hr (hne w (by omega))⟩
    rintro ⟨_ | _, c'⟩ hc'
    · rcases Nat.eq_zero_or_pos c' with rfl | hc
      · exact tame1_stop B (by omega)
      · exact hstart (false, c') hc' fun _ _ => Nat.ne_of_gt hc
    · exact hstart (true, c') hc' fun _ hw => Nat.ne_of_gt hw

end TwoCells

end LeanBF
