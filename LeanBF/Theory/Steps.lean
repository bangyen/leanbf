/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Cells
import LeanBF.Core.DecimalCompiler
import LeanBF.Theory.Row

/-!
# Counting Steps

`RunsIn` is `RunsToWith` with the number of steps. `Takes` is the same for a
program that does no input or output, and sees the tape from the pointer: moving
the pointer shifts the tape. Then what a program does is the same wherever the
pointer is.

`Uniform` is a bound on the steps that holds for many tapes at once. It is what
a claim about a bounded number of steps needs, and it composes, so the bounds
never have to be written out.

## Main definitions

* `RunsIn`: A run of a given number of steps.
* `view`: The tape seen from another cell.
* `Takes`: A run on the tape as the pointer sees it.
* `Sees`: What the pointer sees in a state.
* `Goes`: What a program does, whatever comes after it.
* `Ends`: What a run without input or output leaves behind.
* `Uniform`: A bound on the steps for every tape in a family.
* `OnCell`: The same for a loop, with the pointer on its cell.

## Theorems

* `runsIn_iff`: Runs with and without the count.
* `runsIn_le`: The speed limit: in `n` steps, no number grows by more than `n`.
* `takes_append`: Runs compose.
* `sees_step`: One command, for a state and for what its pointer sees.
* `runsIn_of_takes`: Runs of either kind agree.
* `goes_step`: One command.
* `goes_append`: One after the other.
* `goes_skip`: A loop that does not start.
* `goes_again`: One round of a loop.
* `view_view`: Shifts add up.
* `view_zero`: Not shifting at all.
* `takes_movePtr`: Moving the pointer.
* `uniform_append`: Bounds compose.
* `uniform_nil`: Doing nothing.
* `uniform_movePtr`: Moving the pointer.
* `uniform_congr`: Bounds only depend on the tapes.
* `uniform_atCell`: Doing something at another cell.
* `uniform_atCell_assoc`: The same for a program that is bracketed the other way.
* `update_view`: Writing a cell, seen from it.
* `uniform_incs`: Adding a constant to a cell.
* `uniform_dec`: Subtracting one from a cell.
* `uniform_while_zero`: A loop that does not start.
* `onCell_step`: One round of a loop.
* `onCell_stop`: No more rounds.
* `uniform_while_once`: A loop that runs once.
* `uniform_transfer`: Moving one cell to another, which was empty.
-/

namespace LeanBF

open Function (update)
open Unary (atCell incsAt whileCell)
open Compiler (movePtr)

/-- A run of a given number of steps. -/
inductive RunsIn (cells : Cells) : Nat → Program × State → State → Prop where
  | halt (s : State) : RunsIn cells 0 ([], s) s
  | step {n p s c t} : stepWith cells p s = some c → RunsIn cells n c t →
      RunsIn cells (n + 1) (p, s) t

/-- Runs with and without the count. -/
theorem runsIn_iff {cells : Cells} {c : Program × State} {t : State} :
    RunsToWith cells c t ↔ ∃ n, RunsIn cells n c t := by
  constructor
  · intro h
    induction h with
    | halt s => exact ⟨0, .halt s⟩
    | step _ _ _ _ _ h _ ih => exact ih.elim fun n hn => ⟨n + 1, .step h hn⟩
  · rintro ⟨n, h⟩
    induction h with
    | halt s => exact .halt s
    | step h _ ih => exact .step _ _ _ _ _ h ih

/-- The speed limit: a cell grows by at most one in a step, so in `n` steps no
    number gets more than `n` above what there was to start with. -/
theorem runsIn_le {n M : Nat} {c : Program × State} {t : State}
    (h : RunsIn .unbounded n c t) : (∀ j, c.2.tape j ≤ M) → (∀ x ∈ c.2.input, x ≤ M) →
    (∀ x ∈ c.2.output, x ≤ M) → (∀ j, t.tape j ≤ M + n) ∧ ∀ x ∈ t.output, x ≤ M + n := by
  induction h generalizing M with
  | halt s => exact fun h _ ho => ⟨h, ho⟩
  | @step n p s c t hst _ ih =>
      intro ht hi ho
      have hnext : (∀ j, c.2.tape j ≤ M + 1) ∧ (∀ x ∈ c.2.input, x ≤ M + 1) ∧
          ∀ x ∈ c.2.output, x ≤ M + 1 := by
        have hi' : ∀ x ∈ s.input, x ≤ M + 1 := fun x hx => Nat.le_succ_of_le (hi x hx)
        have ho' : ∀ x ∈ s.output, x ≤ M + 1 := fun x hx => Nat.le_succ_of_le (ho x hx)
        have ht' : ∀ j, s.tape j ≤ M + 1 := fun j => Nat.le_succ_of_le (ht j)
        have hcell : ∀ (f : Nat → Nat), (∀ v ≤ M, f v ≤ M + 1) →
            ∀ j, (s.modifyCell f).tape j ≤ M + 1 := fun f hf j => by
          change (if j = s.ptr then f (s.tape j) else s.tape j) ≤ M + 1
          split_ifs
          · exact hf _ (ht j)
          · exact ht' j
        rcases p with _ | ⟨c, rest⟩
        · cases hst
        · cases c with
          | inc_ptr | dec_ptr => cases hst; exact ⟨ht', hi', ho'⟩
          | inc_val => cases hst; exact ⟨hcell _ fun v hv => Nat.succ_le_succ hv, hi', ho'⟩
          | dec_val =>
              cases hst
              exact ⟨hcell _ fun v hv => Nat.le_trans (Nat.sub_le v 1) (Nat.le_succ_of_le hv),
                hi', ho'⟩
          | read =>
              cases hst
              refine ⟨fun j => ?_, fun x hx => hi' x (List.mem_of_mem_tail hx), ho'⟩
              change (if j = s.ptr then s.input.headD 0 else s.tape j) ≤ M + 1
              split_ifs
              · rcases hs : s.input with _ | ⟨a, l⟩
                · exact Nat.zero_le _
                · exact hi' a (hs ▸ List.mem_cons_self)
              · exact ht' j
          | write =>
              cases hst
              exact ⟨ht', hi', fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ht' _) (ho' x)⟩
          | loop b =>
              by_cases h0 : s.currentVal = 0
              · cases (if_pos h0).symm.trans hst; exact ⟨ht', hi', ho'⟩
              · cases (if_neg h0).symm.trans hst; exact ⟨ht', hi', ho'⟩
      have h := ih hnext.1 hnext.2.1 hnext.2.2
      rw [Nat.add_right_comm] at h
      exact h

/-- The tape seen from another cell. -/
def view (d : Int) (V : Int → Nat) : Int → Nat := fun j => V (j + d)

/-- A run on the tape as the pointer sees it, without input or output. -/
inductive Takes (cells : Cells) : Program → (Int → Nat) → (Int → Nat) → Nat → Prop where
  | nil (V) : Takes cells [] V V 0
  | right {rest V W n} : Takes cells rest (view 1 V) W n →
      Takes cells (.inc_ptr :: rest) V W (n + 1)
  | left {rest V W n} : Takes cells rest (view (-1) V) W n →
      Takes cells (.dec_ptr :: rest) V W (n + 1)
  | inc {rest V W n} : Takes cells rest (update V 0 (cells.incr (V 0))) W n →
      Takes cells (.inc_val :: rest) V W (n + 1)
  | dec {rest V W n} : Takes cells rest (update V 0 (cells.decr (V 0))) W n →
      Takes cells (.dec_val :: rest) V W (n + 1)
  | skip {b rest V W n} : V 0 = 0 → Takes cells rest V W n →
      Takes cells (.loop b :: rest) V W (n + 1)
  | again {b rest V U W n n'} : V 0 ≠ 0 → Takes cells b V U n →
      Takes cells (.loop b :: rest) U W n' → Takes cells (.loop b :: rest) V W (n + n' + 1)

variable {cells : Cells} {p q : Program} {U V W : Int → Nat} {n n' : Nat}

/-- Runs compose. -/
theorem takes_append (h : Takes cells p V U n) (h' : Takes cells q U W n') :
    Takes cells (p ++ q) V W (n + n') := by
  induction h with
  | nil => rwa [Nat.zero_add]
  | right _ ih => rw [Nat.succ_add]; exact .right (ih h')
  | left _ ih => rw [Nat.succ_add]; exact .left (ih h')
  | inc _ ih => rw [Nat.succ_add]; exact .inc (ih h')
  | dec _ ih => rw [Nat.succ_add]; exact .dec (ih h')
  | skip h0 _ ih => rw [Nat.succ_add]; exact .skip h0 (ih h')
  | again h0 hb _ _ ih => rw [Nat.succ_add, Nat.add_assoc]; exact .again h0 hb (ih h')

/-- What the pointer sees in a state. -/
def Sees (s : State) (V : Int → Nat) : Prop := ∀ j, s.tape (s.ptr + j) = V j

/-- The state after a run that ends with the pointer seeing `W`. -/
def Ends (s s' : State) (W : Int → Nat) : Prop :=
  Sees s' W ∧ s'.input = s.input ∧ s'.output = s.output

/-- The program `p` takes `s` to `s'` in exactly `n` steps, whatever comes after
    it. -/
def Goes (cells : Cells) (p : Program) (n : Nat) (s s' : State) : Prop :=
  ∀ (q : Program) (t : State) (N : Nat),
    (RunsIn cells N (q, s') t → RunsIn cells (n + N) (p ++ q, s) t) ∧
    (RunsIn cells N (p ++ q, s) t → ∃ N', N = n + N' ∧ RunsIn cells N' (q, s') t)

/-- One command, for a state and for what its pointer sees. -/
theorem sees_step {s : State} (hs : Sees s V) (rest : Program) :
    (∃ s', stepWith cells (.inc_ptr :: rest) s = some (rest, s') ∧ Ends s s' (view 1 V)) ∧
    (∃ s', stepWith cells (.dec_ptr :: rest) s = some (rest, s') ∧ Ends s s' (view (-1) V)) ∧
    (∃ s', stepWith cells (.inc_val :: rest) s = some (rest, s') ∧
      Ends s s' (update V 0 (cells.incr (V 0)))) ∧
    ∃ s', stepWith cells (.dec_val :: rest) s = some (rest, s') ∧
      Ends s s' (update V 0 (cells.decr (V 0))) := by
  have hset : ∀ (f : Nat → Nat) (j : Int),
      (if s.ptr + j = s.ptr then f (s.tape (s.ptr + j)) else s.tape (s.ptr + j)) =
        update V 0 (f (V 0)) j := fun f j => by
    rw [Function.update_apply, hs j]
    by_cases hj : j = 0
    · rw [if_pos (by omega), if_pos hj, hj]
    · rw [if_neg (by omega), if_neg hj]
  refine ⟨⟨_, rfl, fun j => ?_, rfl, rfl⟩, ⟨_, rfl, fun j => ?_, rfl, rfl⟩,
    ⟨_, rfl, fun j => ?_, rfl, rfl⟩, ⟨_, rfl, fun j => ?_, rfl, rfl⟩⟩
  · change s.tape (s.ptr + 1 + j) = V (j + 1)
    rw [← hs, show s.ptr + 1 + j = s.ptr + (j + 1) by omega]
  · change s.tape (s.ptr - 1 + j) = V (j + -1)
    rw [← hs, show s.ptr - 1 + j = s.ptr + (j + -1) by omega]
  · exact hset cells.incr j
  · exact hset cells.decr j

/-- Runs of either kind agree. Whatever is left of the program can go on from
    where the run ends, and anything the program does passes through there. -/
theorem runsIn_of_takes (h : Takes cells p V W n) : ∀ {s : State}, Sees s V →
    ∃ s', Ends s s' W ∧ Goes cells p n s s' := by
  have hone : ∀ {c : Instruction} {rest : Program} {V V' W : Int → Nat} {n : Nat} {s : State},
      (∀ q : Program, ∃ s', stepWith cells (c :: (rest ++ q)) s = some (rest ++ q, s') ∧
        Ends s s' V') →
      (∀ {s : State}, Sees s V' → ∃ s', Ends s s' W ∧ ∀ (q : Program) (t : State) (N : Nat),
        (RunsIn cells N (q, s') t → RunsIn cells (n + N) (rest ++ q, s) t) ∧
        (RunsIn cells N (rest ++ q, s) t → ∃ N', N = n + N' ∧ RunsIn cells N' (q, s') t)) →
      (∀ q q' s₁ s₂, stepWith cells (c :: (rest ++ q)) s = some (rest ++ q, s₁) →
        stepWith cells (c :: (rest ++ q')) s = some (rest ++ q', s₂) → s₁ = s₂) →
      ∃ s', Ends s s' W ∧ ∀ (q : Program) (t : State) (N : Nat),
        (RunsIn cells N (q, s') t → RunsIn cells (n + 1 + N) (c :: rest ++ q, s) t) ∧
        (RunsIn cells N (c :: rest ++ q, s) t →
          ∃ N', N = n + 1 + N' ∧ RunsIn cells N' (q, s') t) := by
    intro c rest V V' W n s hstep ih huniq
    rcases hstep [] with ⟨u, hu, hsees, hi, ho⟩
    rcases ih hsees with ⟨s', ⟨hs', hi', ho'⟩, hrun⟩
    refine ⟨s', ⟨hs', hi'.trans hi, ho'.trans ho⟩, fun q t N => ?_⟩
    rcases hstep q with ⟨u', hu', _⟩
    cases huniq _ _ _ _ hu hu'
    constructor
    · intro h
      rw [show n + 1 + N = n + N + 1 by omega]
      exact .step hu' ((hrun q t N).1 h)
    · intro h
      cases h with
      | step hst h =>
          cases hu'.symm.trans hst
          rcases (hrun q t _).2 h with ⟨N', rfl, h'⟩
          exact ⟨N', by omega, h'⟩
  induction h with
  | nil => exact fun hs => ⟨_, ⟨hs, rfl, rfl⟩, fun q t N =>
      ⟨fun h => by rw [Nat.zero_add]; exact h, fun h => ⟨N, (Nat.zero_add N).symm, h⟩⟩⟩
  | right _ ih =>
      exact fun hs => hone (V := view 1 V) (fun q => (sees_step hs _).1) ih
        fun _ _ _ _ h h' => by cases h; cases h'; rfl
  | left _ ih =>
      exact fun hs => hone (V := view 1 V) (fun q => (sees_step hs _).2.1) ih
        fun _ _ _ _ h h' => by cases h; cases h'; rfl
  | inc _ ih =>
      exact fun hs => hone (V := view 1 V) (fun q => (sees_step hs _).2.2.1) ih
        fun _ _ _ _ h h' => by cases h; cases h'; rfl
  | dec _ ih =>
      exact fun hs => hone (V := view 1 V) (fun q => (sees_step hs _).2.2.2) ih
        fun _ _ _ _ h h' => by cases h; cases h'; rfl
  | @skip b rest V W n h0 _ ih =>
      intro s hs
      have hcur : s.currentVal = 0 := by rw [← h0, ← hs 0, Int.add_zero]; rfl
      exact hone (V := V) (fun q => ⟨s, if_pos hcur, hs, rfl, rfl⟩) ih
        fun _ _ _ _ h h' => by
          cases (if_pos hcur).symm.trans h
          cases (if_pos hcur).symm.trans h'
          rfl
  | @again b rest V U W n n' h0 _ _ ihb ih =>
      intro s hs
      have hcur : s.currentVal ≠ 0 := fun h => h0 (by rw [← h, ← hs 0, Int.add_zero]; rfl)
      rcases ihb hs with ⟨u, ⟨hu, hi, ho⟩, hbody⟩
      rcases ih hu with ⟨s', ⟨hs', hi', ho'⟩, hrest⟩
      refine ⟨s', ⟨hs', hi'.trans hi, ho'.trans ho⟩, fun q t N => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [show n + n' + 1 + N = n + (n' + N) + 1 by omega]
        refine .step (if_neg hcur) ?_
        rw [List.append_assoc]
        exact (hbody _ t _).1 ((hrest q t N).1 h)
      · cases h with
        | step hst h =>
            cases (if_neg hcur).symm.trans hst
            rw [List.append_assoc] at h
            rcases (hbody _ t _).2 h with ⟨N₁, rfl, h₁⟩
            rcases (hrest q t _).2 h₁ with ⟨N₂, rfl, h₂⟩
            exact ⟨N₂, by omega, h₂⟩

/-- One command. -/
theorem goes_step {c : Instruction} {s s' : State}
    (h : ∀ q, stepWith cells (c :: q) s = some (q, s')) : Goes cells [c] 1 s s' := by
  refine fun q t N => ⟨fun hr => ?_, fun hr => ?_⟩
  · rw [Nat.add_comm]; exact .step (h q) hr
  · cases hr with
    | step hst hr => cases (h q).symm.trans hst; exact ⟨_, Nat.add_comm _ _, hr⟩

/-- One after the other. -/
theorem goes_append {s u s' : State} (h : Goes cells p n s u) (h' : Goes cells q n' u s') :
    Goes cells (p ++ q) (n + n') s s' := by
  refine fun r t N => ⟨fun hr => ?_, fun hr => ?_⟩
  · rw [Nat.add_assoc, List.append_assoc]
    exact (h _ t _).1 ((h' r t N).1 hr)
  · rw [List.append_assoc] at hr
    rcases (h _ t _).2 hr with ⟨N₁, rfl, h₁⟩
    rcases (h' r t _).2 h₁ with ⟨N₂, rfl, h₂⟩
    exact ⟨N₂, by omega, h₂⟩

/-- A loop that does not start. -/
theorem goes_skip {s : State} (b : Program) (h0 : s.currentVal = 0) :
    Goes cells [.loop b] 1 s s := goes_step fun _ => if_pos h0

/-- One round of a loop. -/
theorem goes_again {b : Program} {s u s' : State} (h0 : s.currentVal ≠ 0)
    (h : Goes cells b n s u) (h' : Goes cells [.loop b] n' u s') :
    Goes cells [.loop b] (n + n' + 1) s s' := by
  refine fun r t N => ⟨fun hr => ?_, fun hr => ?_⟩
  · rw [show n + n' + 1 + N = n + n' + N + 1 by omega]
    exact .step (if_neg h0) ((goes_append h h' r t N).1 hr)
  · cases hr with
    | step hst hr =>
        cases (if_neg h0).symm.trans hst
        rcases (goes_append h h' r t _).2 hr with ⟨N', rfl, h₂⟩
        exact ⟨N', by omega, h₂⟩

/-- Shifts add up. -/
theorem view_view (d e : Int) (V : Int → Nat) : view d (view e V) = view (d + e) V :=
  funext fun j => congrArg V (Int.add_assoc j d e)

/-- Not shifting at all. -/
theorem view_zero (V : Int → Nat) : view 0 V = V := funext fun j => congrArg V (Int.add_zero j)

/-- Moving the pointer. -/
theorem takes_movePtr (cells : Cells) (a b : Int) (V : Int → Nat) :
    Takes cells (movePtr a b) V (view (b - a) V) (b - a).natAbs := by
  have hright : ∀ (n : Nat) (V : Int → Nat),
      Takes cells (List.replicate n .inc_ptr) V (view n V) n := by
    intro n
    induction n with
    | zero => intro V; rw [show ((0 : Nat) : Int) = 0 from rfl, view_zero]; exact .nil V
    | succ n ih =>
        intro V
        have h := ih (view 1 V)
        rw [view_view] at h
        exact .right h
  have hleft : ∀ (n : Nat) (V : Int → Nat),
      Takes cells (List.replicate n .dec_ptr) V (view (-n) V) n := by
    intro n
    induction n with
    | zero => intro V; rw [show -((0 : Nat) : Int) = 0 from rfl, view_zero]; exact .nil V
    | succ n ih =>
        intro V
        have h := ih (view (-1) V)
        rw [view_view, show -(n : Int) + -1 = -((n + 1 : Nat) : Int) by omega] at h
        exact .left h
  unfold movePtr
  split_ifs with hab
  · have h := hright (b - a).toNat V
    rw [show (((b - a).toNat : Nat) : Int) = b - a by omega] at h
    rwa [show (b - a).natAbs = (b - a).toNat by omega]
  · have h := hleft (a - b).toNat V
    rw [show -(((a - b).toNat : Nat) : Int) = b - a by omega] at h
    rwa [show (b - a).natAbs = (a - b).toNat by omega]

variable {ι : Type} {F G H : ι → Int → Nat}

/-- A bound on the steps that holds for every tape in a family. -/
def Uniform (cells : Cells) (p : Program) (F G : ι → Int → Nat) : Prop :=
  ∃ K, ∀ i, ∃ n ≤ K, Takes cells p (F i) (G i) n

/-- Bounds compose. -/
theorem uniform_append (h : Uniform cells p F G) (h' : Uniform cells q G H) :
    Uniform cells (p ++ q) F H := by
  rcases h with ⟨K, h⟩
  rcases h' with ⟨K', h'⟩
  refine ⟨K + K', fun i => ?_⟩
  rcases h i with ⟨n, hn, h⟩
  rcases h' i with ⟨n', hn', h'⟩
  exact ⟨n + n', by omega, takes_append h h'⟩

/-- Doing nothing. -/
theorem uniform_nil (F : ι → Int → Nat) : Uniform cells [] F F :=
  ⟨0, fun _ => ⟨0, Nat.le_refl _, .nil _⟩⟩

/-- Moving the pointer. -/
theorem uniform_movePtr (a b : Int) (F : ι → Int → Nat) :
    Uniform cells (movePtr a b) F fun i => view (b - a) (F i) :=
  ⟨_, fun _ => ⟨_, Nat.le_refl _, takes_movePtr cells a b _⟩⟩

/-- Bounds only depend on the tapes. -/
theorem uniform_congr {F' G' : ι → Int → Nat} (h : Uniform cells p F G) (hF : ∀ i, F' i = F i)
    (hG : ∀ i, G' i = G i) : Uniform cells p F' G' := by
  rw [funext hF, funext hG]
  exact h

/-- Doing something at another cell. -/
theorem uniform_atCell {z : Int}
    (h : Uniform cells p (fun i => view z (F i)) fun i => view z (G i)) :
    Uniform cells (atCell z p) F G := by
  have h1 := uniform_movePtr (cells := cells) 0 z F
  have h2 := uniform_movePtr (cells := cells) z 0 fun i => view z (G i)
  rw [Int.sub_zero] at h1
  have hback : (fun i => view (0 - z) (view z (G i))) = G := funext fun i => by
    rw [view_view, show 0 - z + z = 0 by omega, view_zero]
  rw [hback] at h2
  exact uniform_append (uniform_append h1 h) h2

/-- The same for a program that is bracketed the other way. -/
theorem uniform_atCell_assoc {z : Int}
    (h : Uniform cells p (fun i => view z (F i)) fun i => view z (G i)) :
    Uniform cells (movePtr 0 z ++ (p ++ movePtr z 0)) F G := by
  rw [← List.append_assoc]
  exact uniform_atCell h

/-- Writing a cell, seen from it. -/
theorem update_view (V : Int → Nat) (z : Int) (v : Nat) :
    update (view z V) 0 v = view z (update V z v) := funext fun j => by
  unfold view
  rw [Function.update_apply, Function.update_apply]
  exact if_congr (by omega) rfl rfl

variable {bound : Nat}

/-- Adding a constant to a cell. -/
theorem uniform_incs (hc : cells.ExactTo bound) (z : Int) (c : Nat) (F : ι → Int → Nat)
    (hF : ∀ i, F i z + c ≤ bound) :
    Uniform cells (incsAt z c) F fun i => update (F i) z (F i z + c) := by
  have h : ∀ (c : Nat) (V : Int → Nat), V z + c ≤ bound →
      Takes cells (List.replicate c .inc_val) (view z V)
        (view z (update V z (V z + c))) c := by
    intro c
    induction c with
    | zero => intro V _; rw [Nat.add_zero, Function.update_eq_self]; exact .nil _
    | succ c ih =>
        intro V hV
        have hcell : view z V 0 = V z := congrArg V (Int.zero_add z)
        have hrest := ih (update V z (V z + 1)) (by rw [Function.update_self]; omega)
        rw [Function.update_self, Function.update_idem, ← update_view,
          show V z + 1 + c = V z + (c + 1) by omega] at hrest
        refine .inc ?_
        rw [hcell, hc.incr_eq _ (by omega)]
        exact hrest
  exact uniform_atCell ⟨c, fun i => ⟨c, Nat.le_refl _, h c (F i) (hF i)⟩⟩

/-- Subtracting one from a cell. -/
theorem uniform_dec (hc : cells.ExactTo bound) (z : Int) (F : ι → Int → Nat) (v : ι → Nat)
    (hF : ∀ i, F i z = v i + 1) (hv : ∀ i, v i + 1 ≤ bound) :
    Uniform cells (atCell z [.dec_val]) F fun i => update (F i) z (v i) := by
  refine uniform_atCell ⟨1, fun i => ⟨1, Nat.le_refl _, .dec ?_⟩⟩
  have hcell : view z (F i) 0 = v i + 1 := (congrArg (F i) (Int.zero_add z)).trans (hF i)
  dsimp only
  rw [hcell, hc.decr_eq _ (hv i), update_view]
  exact .nil _

/-- A loop that does not start. -/
theorem uniform_while_zero {z : Int} (h0 : ∀ i, F i z = 0) :
    Uniform cells (whileCell z p) F F :=
  uniform_atCell ⟨1, fun i => ⟨1, Nat.le_refl _,
    .skip ((congrArg (F i) (Int.zero_add z)).trans (h0 i)) (.nil _)⟩⟩

/-- The loop itself, with the pointer on its cell. -/
def OnCell (cells : Cells) (z : Int) (p : Program) (F G : ι → Int → Nat) : Prop :=
  Uniform cells [.loop (movePtr z 0 ++ p ++ movePtr 0 z)] (fun i => view z (F i))
    fun i => view z (G i)

/-- One round of a loop. -/
theorem onCell_step {z : Int} (h0 : ∀ i, F i z ≠ 0) (h : Uniform cells p F G)
    (h' : OnCell cells z p G H) : OnCell cells z p F H := by
  have h1 := uniform_movePtr (cells := cells) z 0 fun i => view z (F i)
  have hback : (fun i => view (0 - z) (view z (F i))) = F := funext fun i => by
    rw [view_view, show 0 - z + z = 0 by omega, view_zero]
  rw [hback] at h1
  have h2 := uniform_movePtr (cells := cells) 0 z G
  rw [Int.sub_zero] at h2
  rcases uniform_append (uniform_append h1 h) h2 with ⟨K, hK⟩
  rcases h' with ⟨K', hK'⟩
  refine ⟨K + K' + 1, fun i => ?_⟩
  rcases hK i with ⟨n, hn, hr⟩
  rcases hK' i with ⟨n', hn', hr'⟩
  exact ⟨n + n' + 1, by omega,
    .again (fun h => h0 i ((congrArg (F i) (Int.zero_add z)).symm.trans h)) hr hr'⟩

/-- No more rounds. -/
theorem onCell_stop {z : Int} (h0 : ∀ i, F i z = 0) : OnCell cells z p F F :=
  ⟨1, fun i => ⟨1, Nat.le_refl _,
    .skip ((congrArg (F i) (Int.zero_add z)).trans (h0 i)) (.nil _)⟩⟩

/-- A loop that runs once. -/
theorem uniform_while_once {z : Int} (h0 : ∀ i, F i z ≠ 0) (h : Uniform cells p F G)
    (h1 : ∀ i, G i z = 0) : Uniform cells (whileCell z p) F G :=
  uniform_atCell (onCell_step h0 h (onCell_stop h1))

/-- Moving one cell to another, which was empty. -/
theorem uniform_transfer (hc : cells.ExactTo bound) {x y : Int} (hxy : x ≠ y) (v : Nat)
    (hv : v ≤ bound) (hx : ∀ i, F i x = 0) (hy : ∀ i, F i y = 0) :
    Uniform cells (whileCell x (atCell x [.dec_val] ++ atCell y [.inc_val]))
      (fun i => update (F i) x v) fun i => update (F i) y v := by
  have h : ∀ a b, a + b = v → OnCell cells x (atCell x [.dec_val] ++ atCell y [.inc_val])
      (fun i => update (update (F i) x a) y b) fun i => update (F i) y v := by
    intro a
    induction a with
    | zero =>
        intro b hb
        have heq : (fun i => update (update (F i) x 0) y b) = fun i => update (F i) y v :=
          funext fun i => by
            rw [show b = v by omega, ← hx i, Function.update_eq_self]
        rw [heq]
        exact onCell_stop fun i => by rw [Function.update_of_ne hxy]; exact hx i
    | succ a ih =>
        intro b hb
        refine onCell_step (G := fun i => update (update (F i) x a) y (b + 1))
          (fun i => ?_) ?_ (ih (b + 1) (by omega))
        · rw [Function.update_of_ne hxy, Function.update_self]
          exact Nat.succ_ne_zero a
        · have h1 := uniform_dec hc x (fun i => update (update (F i) x (a + 1)) y b) (fun _ => a)
            (fun i => by dsimp only; rw [Function.update_of_ne hxy, Function.update_self])
            (fun _ => by dsimp only; omega)
          have h2 := uniform_incs hc y 1
            (fun i => update (update (update (F i) x (a + 1)) y b) x a)
            (fun i => by
              dsimp only; rw [Function.update_of_ne hxy.symm, Function.update_self]; omega)
          refine uniform_append h1 ?_
          have heq : (fun i => update (update (update (update (F i) x (a + 1)) y b) x a) y
              (update (update (update (F i) x (a + 1)) y b) x a y + 1))
              = fun i => update (update (F i) x a) y (b + 1) := funext fun i => by
            rw [Function.update_of_ne hxy.symm, Function.update_self,
              Function.update_comm hxy.symm, Function.update_idem, Function.update_idem]
          rw [heq] at h2
          exact h2
  have h0 := h v 0 (Nat.add_zero v)
  have heq : (fun i => update (update (F i) x v) y 0) = fun i => update (F i) x v :=
    funext fun i => by
      have hz : update (F i) x v y = 0 := by rw [Function.update_of_ne hxy.symm]; exact hy i
      rw [← hz, Function.update_eq_self]
  rw [heq] at h0
  exact uniform_atCell h0

end LeanBF
