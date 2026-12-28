/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Ring
import Mathlib.Logic.Relation
import Mathlib.Order.Iterate

/-!
# Programs as Relations

A description of what a program does that is built from its parts: `Sem` turns a
sequence into a composition and a loop into an iteration. It works for any kind
of state, so that a program can be run on a simplified state as well as on the
real one. A run may also give up, which is written `none`.

`Cells2` is the simplified state for two cells: the current cell and the other
one. On two cells moving left or right swaps them.

## Main definitions

* `Rel`: What a program can lead to, or `none` if it gives up.
* `Then`: One after the other.
* `Iter`: A loop.
* `Sem`: A program as a relation.
* `Functional`: At most one result.
* `Round`: One round of a loop.
* `Cells2`: The current cell and the other one.
* `act`: What a command does to two cells.
* `Real2`: Two cells with input and output.
* `actReal`: What a command does to them.
* `curReal`: The current cell.
* `Shows`: The two cells of a ring, the current one first.

## Theorems

* `program_induct`: Induction over programs.
* `sem_cons`: A command and then the rest.
* `functional_then`: Composition keeps results unique.
* `functional_iter`: So does iteration.
* `sem_functional`: A program has at most one result.
* `iter_reach`: Where a loop ends is somewhere it reaches.
* `iter_next`: A loop that halts still halts one round later.
* `sem_append`: A sequence is one part after the other.
* `iter_of_real_nil`: The same for a loop on its own.
* `iter_of_real_cons`: The same for a loop on its own.
* `sem_of_ring`: Runs on a ring of two cells are such runs.
* `abs_of_real_nil`: With no input left, `,` reads zero.
* `input_suffix`: The input left is the end of the input given.
* `iter_input_suffix`: The same for a loop on its own.
* `abs_of_real_cons`: With input left, a run leaves it alone or gives up.
-/

namespace LeanBF

namespace TwoCells

/-- Induction over programs, with one case for the commands and one for loops. -/
theorem program_induct {P : Program → Prop} (nil : P [])
    (cmd : ∀ c rest, (∀ b, c ≠ .loop b) → P rest → P (c :: rest))
    (loop : ∀ b rest, P b → P rest → P (.loop b :: rest)) : ∀ p, P p
  | [] => nil
  | .loop b :: rest =>
    loop b rest (program_induct nil cmd loop b) (program_induct nil cmd loop rest)
  | .inc_ptr :: rest | .dec_ptr :: rest | .inc_val :: rest | .dec_val :: rest | .read :: rest
  | .write :: rest => cmd _ rest nofun (program_induct nil cmd loop rest)

/-- What a program can lead to, or `none` if it gives up. -/
abbrev Rel (σ : Type) := σ → Option σ → Prop

variable {σ : Type} {cur : σ → Nat} {R B : Rel σ}

/-- One after the other. -/
def Then (R S : Rel σ) : Rel σ := fun s r =>
  (R s none ∧ r = none) ∨ ∃ t, R s (some t) ∧ S t r

/-- A loop, where `cur` is the cell it tests. -/
inductive Iter (cur : σ → Nat) (B : Rel σ) : σ → Option σ → Prop where
  | stop {s} : cur s = 0 → Iter cur B s (some s)
  | quit {s} : cur s ≠ 0 → B s none → Iter cur B s none
  | next {s t r} : cur s ≠ 0 → B s (some t) → Iter cur B t r → Iter cur B s r

/-- A program as a relation, given what the commands do. -/
def Sem (cur : σ → Nat) (a : Instruction → σ → Option σ) : Program → Rel σ
  | [] => fun s r => r = some s
  | .loop b :: rest => Then (Iter cur (Sem cur a b)) (Sem cur a rest)
  | c :: rest => Then (fun s r => r = a c s) (Sem cur a rest)

/-- A command and then the rest. -/
theorem sem_cons {a : Instruction → σ → Option σ} {c : Instruction} (h : ∀ b, c ≠ .loop b)
    (rest : Program) : Sem cur a (c :: rest) = Then (fun s r => r = a c s) (Sem cur a rest) := by
  cases c with
  | loop b => exact absurd rfl (h b)
  | inc_ptr | dec_ptr | inc_val | dec_val | read | write => rw [Sem]; exact nofun

/-- At most one result. -/
def Functional (R : Rel σ) : Prop := ∀ s r r', R s r → R s r' → r = r'

/-- Composition keeps results unique. -/
theorem functional_then {S : Rel σ} (hR : Functional R) (hS : Functional S) :
    Functional (Then R S) := by
  rintro s r r' (⟨h, rfl⟩ | ⟨t, h, hr⟩) (⟨h', rfl⟩ | ⟨t', h', hr'⟩)
  · rfl
  · cases hR _ _ _ h h'
  · cases hR _ _ _ h h'
  · cases hR _ _ _ h h'
    exact hS _ _ _ hr hr'

/-- So does iteration. -/
theorem functional_iter (hB : Functional B) : Functional (Iter cur B) := by
  intro s r r' h
  induction h with
  | stop h0 => intro h'; cases h' with
    | stop => rfl
    | quit h => exact absurd h0 h
    | next h => exact absurd h0 h
  | quit h0 h => intro h'; cases h' with
    | stop h' => exact absurd h' h0
    | quit => rfl
    | next _ h' => cases hB _ _ _ h h'
  | next h0 h _ ih => intro h'; cases h' with
    | stop h' => exact absurd h' h0
    | quit _ h' => cases hB _ _ _ h h'
    | next _ h' hr => cases hB _ _ _ h h'; exact ih hr

/-- A program has at most one result. -/
theorem sem_functional (a : Instruction → σ → Option σ) (p : Program) :
    Functional (Sem cur a p) := by
  induction p using program_induct with
  | nil => rintro s r r' h h'; rw [Sem] at h h'; rw [h, h']
  | cmd c rest hc ih =>
      rw [sem_cons hc]
      exact functional_then (fun _ _ _ h h' => h.trans h'.symm) ih
  | loop b rest hb ih => rw [Sem]; exact functional_then (functional_iter hb) ih

/-- One round of a loop. -/
def Round (cur : σ → Nat) (B : Rel σ) (s t : σ) : Prop := cur s ≠ 0 ∧ B s (some t)

/-- Where a loop ends is somewhere it reaches. -/
theorem iter_reach {s t : σ} (h : Iter cur B s (some t)) :
    Relation.ReflTransGen (Round cur B) s t := by
  generalize hr : some t = r at h
  induction h with
  | stop => cases hr; exact .refl
  | quit => cases hr
  | next h0 h _ ih => exact .head ⟨h0, h⟩ (ih hr)

/-- A loop that halts still halts one round later. -/
theorem iter_next (hB : Functional B) {s t : σ} {r : Option σ} (h : Iter cur B s r)
    (ht : Round cur B s t) : Iter cur B t r := by
  cases h with
  | stop h0 => exact absurd h0 ht.1
  | quit _ h => cases hB _ _ _ h ht.2
  | next _ h hr => cases hB _ _ _ h ht.2; exact hr

/-- A sequence is one part after the other. -/
theorem sem_append {a : Instruction → σ → Option σ} (p q : Program) {s : σ} {r : Option σ}
    (h : Sem cur a (p ++ q) s r) : Then (Sem cur a p) (Sem cur a q) s r := by
  have hassoc : ∀ {R S T : Rel σ} {s r}, Then R (Then S T) s r → Then (Then R S) T s r := by
    rintro R S T s r (⟨h, rfl⟩ | ⟨t, h, ⟨h', rfl⟩ | ⟨u, h', hr⟩⟩)
    · exact .inl ⟨.inl ⟨h, rfl⟩, rfl⟩
    · exact .inl ⟨.inr ⟨t, h, h'⟩, rfl⟩
    · exact .inr ⟨u, .inr ⟨t, h, h'⟩, hr⟩
  have hmono : ∀ {R S T : Rel σ}, (∀ s r, S s r → T s r) → ∀ {s r}, Then R S s r → Then R T s r :=
    fun hST => fun h => h.imp id fun ⟨t, h, hr⟩ => ⟨t, h, hST _ _ hr⟩
  induction p using program_induct generalizing s r with
  | nil => exact .inr ⟨s, by rw [Sem], h⟩
  | cmd c rest hc ih =>
      rw [List.cons_append, sem_cons hc] at h
      rw [sem_cons hc]
      exact hassoc (hmono (fun _ _ => ih) h)
  | loop b rest _ ih =>
      rw [List.cons_append, Sem] at h
      rw [Sem]
      exact hassoc (hmono (fun _ _ => ih) h)

/-- The current cell and the other one. -/
abbrev Cells2 := Nat × Nat

/-- What a command does to two cells. If `z` holds then `,` reads zero, as it
    does once the input is used up. Otherwise the run gives up there. -/
def act (z : Bool) : Instruction → Cells2 → Option Cells2
  | .inc_ptr, (x, y) => some (y, x)
  | .dec_ptr, (x, y) => some (y, x)
  | .inc_val, (x, y) => some (x + 1, y)
  | .dec_val, (x, y) => some (x - 1, y)
  | .read, (_, y) => if z then some (0, y) else none
  | .write, s => some s
  | .loop _, _ => none

/-- Two cells with input and output. -/
abbrev Real2 := Cells2 × List Nat × List Nat

/-- What a command does to two cells, the input and the output. -/
def actReal : Instruction → Real2 → Option Real2
  | .inc_ptr, ((x, y), i, o) => some ((y, x), i, o)
  | .dec_ptr, ((x, y), i, o) => some ((y, x), i, o)
  | .inc_val, ((x, y), i, o) => some ((x + 1, y), i, o)
  | .dec_val, ((x, y), i, o) => some ((x - 1, y), i, o)
  | .read, ((_, y), i, o) => some ((i.headD 0, y), i.tail, o)
  | .write, ((x, y), i, o) => some ((x, y), i, x :: o)
  | .loop _, _ => none

/-- The current cell. -/
abbrev curReal (s : Real2) : Nat := s.1.1

/-- The two cells of a ring, the current one first. -/
def Shows (s : RingState) (c : Real2) : Prop :=
  s.input = c.2.1 ∧ s.output = c.2.2 ∧
    ((s.ptr = 0 ∧ s.tape = [c.1.1, c.1.2]) ∨ (s.ptr = 1 ∧ s.tape = [c.1.2, c.1.1]))

/-- Runs on a ring of two cells are such runs. -/
theorem sem_of_ring {c : Program × RingState} {t : RingState}
    (h : RingRunsTo .unbounded c t) : ∀ {s : Real2}, Shows c.2 s →
      ∃ t', Sem curReal actReal c.1 s (some t') ∧ Shows t t' := by
  induction h with
  | halt s => exact fun hs => ⟨_, by rw [Sem], hs⟩
  | step p s s' p' t hstep _ ih =>
      rintro ⟨⟨x, y⟩, i, o⟩ hs
      dsimp only at hs ⊢
      have hcell : s.cell = x := by
        rcases s with ⟨ptr, tape, _, _⟩
        unfold Shows at hs
        dsimp only at hs
        rcases hs with ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rfl
      cases p with
      | nil => cases hstep
      | cons c rest =>
          by_cases hc : ∃ b, c = .loop b
          · rcases hc with ⟨b, rfl⟩
            change (if s.cell = 0 then _ else _) = _ at hstep
            rw [hcell] at hstep
            by_cases h0 : x = 0
            · rw [if_pos h0] at hstep
              cases hstep
              rcases ih hs with ⟨t', ht, hshow⟩
              exact ⟨t', by rw [Sem]; exact .inr ⟨_, .stop h0, ht⟩, hshow⟩
            · rw [if_neg h0] at hstep
              cases hstep
              rcases ih hs with ⟨t', ht, hshow⟩
              rw [List.append_assoc] at ht
              refine ⟨t', ?_, hshow⟩
              rcases sem_append _ _ ht with ⟨_, h⟩ | ⟨u, hu, ht⟩
              · cases h
              · change Sem _ _ (.loop b :: rest) _ _ at ht
                rw [Sem] at ht ⊢
                rcases ht with ⟨_, h⟩ | ⟨v, hv, ht⟩
                · cases h
                · exact .inr ⟨v, .next h0 hu hv, ht⟩
          · have hc' : ∀ b, c ≠ .loop b := fun b hb => hc ⟨b, hb⟩
            have hnext : ∃ u, actReal c ((x, y), i, o) = some u ∧ Shows s' u ∧ p' = rest := by
              rcases s with ⟨ptr, tape, _, _⟩
              unfold Shows at hs
              dsimp only at hs
              cases c with
              | loop b => exact absurd rfl (hc' b)
              | inc_ptr | dec_ptr | inc_val | dec_val | read | write =>
                  rcases hs with ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> cases hstep <;>
                    first
                    | exact ⟨_, rfl, ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩, rfl⟩
                    | exact ⟨_, rfl, ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩, rfl⟩
            rcases hnext with ⟨u, hu, hshow, rfl⟩
            rcases ih hshow with ⟨t', ht, hshow'⟩
            exact ⟨t', by rw [sem_cons hc']; exact .inr ⟨u, hu.symm, ht⟩, hshow'⟩

/-- With no input left, `,` reads zero. -/
theorem abs_of_real_nil (p : Program) : ∀ {c : Cells2} {o : List Nat} {t : Real2},
    Sem curReal actReal p (c, [], o) (some t) → t.2.1 = [] ∧ Sem Prod.fst (act true) p c (some
        t.1) := by
  induction p using program_induct with
  | nil => intro c o t h; rw [Sem] at h; cases h; exact ⟨rfl, by rw [Sem]⟩
  | cmd c rest hc ih =>
      rintro ⟨x, y⟩ o t h
      rw [sem_cons hc] at h ⊢
      rcases h with ⟨_, h⟩ | ⟨u, hu, ht⟩
      · cases h
      · cases c with
        | loop b => exact absurd rfl (hc b)
        | inc_ptr | dec_ptr | inc_val | dec_val | read | write =>
            cases hu
            exact ⟨(ih ht).1, .inr ⟨_, rfl, (ih ht).2⟩⟩
  | loop b rest hb ih =>
      have hloop : ∀ {s : Real2} {r}, Iter curReal (Sem curReal actReal b) s r → s.2.1 = [] →
          ∀ t, r = some t → t.2.1 = [] ∧ Iter Prod.fst (Sem Prod.fst (act true) b) s.1 (some t.1)
              := by
        intro s r h
        induction h with
        | stop h0 => intro hs t ht; cases ht; exact ⟨hs, .stop h0⟩
        | quit => intro _ t ht; cases ht
        | @next s u r h0 h _ ihr =>
            intro hs t ht
            rcases s with ⟨c, i, o⟩
            cases hs
            rcases hb h with ⟨hu, hb'⟩
            rcases ihr hu t ht with ⟨hi, hrun⟩
            exact ⟨hi, .next h0 hb' hrun⟩
      intro c o t h
      rw [Sem] at h ⊢
      rcases h with ⟨_, h⟩ | ⟨u, hu, ht⟩
      · cases h
      · rcases hloop hu rfl u rfl with ⟨hi, hrun⟩
        rcases u with ⟨cu, i, ou⟩
        cases hi
        exact ⟨(ih ht).1, .inr ⟨_, hrun, (ih ht).2⟩⟩

/-- The same for a loop on its own. -/
theorem iter_of_real_nil {b : Program} {s t : Real2} (hs : s.2.1 = [])
    (h : Iter curReal (Sem curReal actReal b) s (some t)) :
    t.2.1 = [] ∧ Iter Prod.fst (Sem Prod.fst (act true) b) s.1 (some t.1) := by
  rcases s with ⟨c, i, o⟩
  cases hs
  have hrun := abs_of_real_nil [.loop b] (c := c) (o := o) (t := t)
    (by rw [Sem]; exact .inr ⟨t, h, by rw [Sem]⟩)
  refine ⟨hrun.1, ?_⟩
  have h' := hrun.2
  rw [Sem] at h'
  rcases h' with ⟨_, h'⟩ | ⟨u, hu, ht⟩
  · cases h'
  · rw [Sem] at ht
    cases ht
    exact hu

/-- The input left is the end of the input given. -/
theorem input_suffix (p : Program) : ∀ {s t : Real2},
    Sem curReal actReal p s (some t) → t.2.1 <:+ s.2.1 := by
  induction p using program_induct with
  | nil => intro s t h; rw [Sem] at h; cases h; exact List.suffix_refl _
  | cmd c rest hc ih =>
      rintro ⟨⟨x, y⟩, i, o⟩ t h
      rw [sem_cons hc] at h
      rcases h with ⟨_, h⟩ | ⟨u, hu, ht⟩
      · cases h
      · cases c with
        | loop b => exact absurd rfl (hc b)
        | read => cases hu; exact (ih ht).trans (List.tail_suffix i)
        | inc_ptr | dec_ptr | inc_val | dec_val | write => cases hu; have h := ih ht; exact h
  | loop b rest hb ih =>
      have hloop : ∀ {s : Real2} {r}, Iter curReal (Sem curReal actReal b) s r →
          ∀ t, r = some t → t.2.1 <:+ s.2.1 := by
        intro s r h
        induction h with
        | stop => intro t ht; cases ht; exact List.suffix_refl _
        | quit => intro t ht; cases ht
        | next _ h _ ihr => exact fun t ht => (ihr t ht).trans (hb h)
      intro s t h
      rw [Sem] at h
      rcases h with ⟨_, h⟩ | ⟨u, hu, ht⟩
      · cases h
      · exact (ih ht).trans (hloop hu u rfl)

/-- The same for a loop on its own. -/
theorem iter_input_suffix {b : Program} {s t : Real2}
    (h : Iter curReal (Sem curReal actReal b) s (some t)) : t.2.1 <:+ s.2.1 :=
  input_suffix [.loop b] (by rw [Sem]; exact .inr ⟨t, h, by rw [Sem]⟩)

/-- With input left, a run either leaves it alone or gives up on reaching the
    `,`. -/
theorem abs_of_real_cons {i : List Nat} (hi : i ≠ []) (p : Program) :
    ∀ {c : Cells2} {o : List Nat} {t : Real2}, Sem curReal actReal p (c, i, o) (some t) →
      (t.2.1 = i ∧ Sem Prod.fst (act false) p c (some t.1)) ∨
        (t.2.1.length < i.length ∧ Sem Prod.fst (act false) p c none) := by
  induction p using program_induct with
  | nil => intro c o t h; rw [Sem] at h; cases h; exact .inl ⟨rfl, by rw [Sem]⟩
  | cmd c rest hc ih =>
      rintro ⟨x, y⟩ o t h
      rw [sem_cons hc] at h ⊢
      rcases h with ⟨_, h⟩ | ⟨u, hu, ht⟩
      · cases h
      · cases c with
        | loop b => exact absurd rfl (hc b)
        | read =>
            cases hu
            refine .inr ⟨Nat.lt_of_le_of_lt (input_suffix rest ht).length_le ?_, .inl ⟨rfl, rfl⟩⟩
            rcases i with _ | ⟨a, i⟩
            · exact absurd rfl hi
            · exact Nat.lt_succ_self _
        | inc_ptr | dec_ptr | inc_val | dec_val | write =>
            cases hu
            exact (ih ht).imp (fun h => ⟨h.1, .inr ⟨_, rfl, h.2⟩⟩)
              fun h => ⟨h.1, .inr ⟨_, rfl, h.2⟩⟩
  | loop b rest hb ih =>
      have hloop : ∀ {s : Real2} {r}, Iter curReal (Sem curReal actReal b) s r → s.2.1 = i →
          ∀ t, r = some t →
            (t.2.1 = i ∧ Iter Prod.fst (Sem Prod.fst (act false) b) s.1 (some t.1)) ∨
              (t.2.1.length < i.length ∧ Iter Prod.fst (Sem Prod.fst (act false) b) s.1 none) := by
        intro s r h
        induction h with
        | stop h0 => intro hs t ht; cases ht; exact .inl ⟨hs, .stop h0⟩
        | quit => intro _ t ht; cases ht
        | @next s u r h0 h hr ihr =>
            intro hs t ht
            rcases s with ⟨c, i', o⟩
            cases hs
            rcases hb h with ⟨hu, hb'⟩ | ⟨hu, hb'⟩
            · exact (ihr hu t ht).imp (fun h => ⟨h.1, .next h0 hb' h.2⟩)
                fun h => ⟨h.1, .next h0 hb' h.2⟩
            · cases ht
              exact .inr ⟨Nat.lt_of_le_of_lt (iter_input_suffix hr).length_le hu, .quit h0 hb'⟩
      intro c o t h
      rw [Sem] at h ⊢
      rcases h with ⟨_, h⟩ | ⟨u, hu, ht⟩
      · cases h
      · rcases hloop hu rfl u rfl with ⟨hi', hrun⟩ | ⟨hi', hrun⟩
        · rcases u with ⟨cu, i', ou⟩
          cases hi'
          exact (ih ht).imp (fun h => ⟨h.1, .inr ⟨_, hrun, h.2⟩⟩)
            fun h => ⟨h.1, .inr ⟨_, hrun, h.2⟩⟩
        · exact .inr ⟨Nat.lt_of_le_of_lt (input_suffix rest ht).length_le hi', .inl ⟨hrun, rfl⟩⟩

/-- The same for a loop on its own. -/
theorem iter_of_real_cons {b : Program} {s t : Real2} (hs : s.2.1 ≠ [])
    (h : Iter curReal (Sem curReal actReal b) s (some t)) :
    ∃ r, Iter Prod.fst (Sem Prod.fst (act false) b) s.1 r := by
  rcases s with ⟨c, i, o⟩
  have hget : ∀ r, Sem Prod.fst (act false) [.loop b] c r →
      ∃ r, Iter Prod.fst (Sem Prod.fst (act false) b) c r := by
    intro r hr
    rw [Sem] at hr
    rcases hr with ⟨hr, _⟩ | ⟨u, hu, _⟩
    · exact ⟨_, hr⟩
    · exact ⟨_, hu⟩
  exact (abs_of_real_cons hs [.loop b] (c := c) (o := o) (t := t)
    (by rw [Sem]; exact .inr ⟨t, h, by rw [Sem]⟩)).elim (fun h => hget _ h.2) fun h => hget _ h.2

end TwoCells

end LeanBF
