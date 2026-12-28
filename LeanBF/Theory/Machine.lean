/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Binary

/-!
# Turing Machines for Brainfuck Programs

`turing_computes_bits` runs a Turing machine as a Brainfuck program at a constant
cost. Here is the way back, and it costs nothing: a program with cells up to `B` is
a Turing machine with `B + 1` symbols, and they halt after the same number of steps
(`program_is_machine`). So the two are as fast as each other.

A state of the machine is what is left of the program. A program only ever reaches
finitely many of those (`rests`). A Turing machine has no input or output, so the
program gets its data on the tape.

## Main definitions

* `rests`: Everything that can be left of a program, given what follows it.
* `follow`: What the machine does in a state.
* `Shows`: The machine's tape is the one the pointer sees.
* `apply`: The tape after a move or a write.
* `Cells.Within`: The cells hold at most `B`.

## Theorems

* `rests_cons`: What can be left when the first command is not a loop.
* `self_mem_rests`: Nothing done yet.
* `finite_rests`: A program leaves finitely many programs.
* `rests_next`: What is left after a command is among them.
* `follow_mem_rests`: The machine stays among them.
* `within_byte`: Bytes hold at most `255`.
* `shows_step`: A step of the program is a step of the machine.
* `program_is_machine`: The two halt after the same number of steps.
-/

namespace LeanBF

open Turing Tm

/-- Everything that can be left of the program `p` followed by `r`. Inside a loop,
    the loop itself and what comes after it follow. -/
def rests : Program → Program → Set Program
  | [], r => {r}
  | .loop b :: p, r => {.loop b :: p ++ r} ∪ (rests b (.loop b :: p ++ r) ∪ rests p r)
  | c :: p, r => {c :: p ++ r} ∪ rests p r

/-- What can be left of a program that starts with a command that is not a loop. -/
theorem rests_cons {c : Instruction} (hc : ∀ b, c ≠ .loop b) (p r : Program) :
    rests (c :: p) r = {c :: p ++ r} ∪ rests p r := by
  cases c with
  | loop b => exact absurd rfl (hc b)
  | _ => rw [rests]; exact nofun

/-- Nothing done yet. -/
theorem self_mem_rests (p r : Program) : p ++ r ∈ rests p r := by
  rcases p with _ | ⟨c, p⟩
  · rw [rests]; exact rfl
  · cases c with
    | loop b => rw [rests]; exact .inl rfl
    | _ => rw [rests_cons]; exacts [.inl rfl, nofun]

/-- A program and what follows leave finitely many programs. -/
theorem finite_rests : ∀ p r : Program, (rests p r).Finite
  | [], r => by rw [rests]; exact Set.finite_singleton r
  | .loop b :: p, r => by
      rw [rests]
      exact (Set.finite_singleton _).union ((finite_rests b _).union (finite_rests p r))
  | .inc_ptr :: p, r | .dec_ptr :: p, r | .inc_val :: p, r | .dec_val :: p, r
  | .read :: p, r | .write :: p, r => by
      rw [rests_cons]
      · exact (Set.finite_singleton _).union (finite_rests p r)
      · exact nofun

/-- After a command, either way out of a loop included, what is left is still one of
    these programs. -/
theorem rests_next : ∀ (p r x : Program), x ∈ rests p r → x = r ∨ ∃ c q, x = c :: q ∧
    q ∈ rests p r ∧ ∀ b, c = .loop b → b ++ .loop b :: q ∈ rests p r
  | [], r, x, h => by rw [rests] at h; exact .inl h
  | .loop b :: p, r, x, h => by
      rw [rests] at h ⊢
      have hself : ∃ c q, (.loop b :: p ++ r : Program) = c :: q ∧
          q ∈ ({.loop b :: p ++ r} ∪ (rests b (.loop b :: p ++ r) ∪ rests p r) : Set Program) ∧
          ∀ b', c = .loop b' → b' ++ .loop b' :: q ∈
            ({.loop b :: p ++ r} ∪ (rests b (.loop b :: p ++ r) ∪ rests p r) : Set Program) := by
        refine ⟨.loop b, p ++ r, rfl, .inr (.inr (self_mem_rests p r)), fun b' h => ?_⟩
        cases h
        exact .inr (.inl (self_mem_rests b _))
      rcases h with h | h | h
      · cases Set.mem_singleton_iff.mp h
        exact .inr hself
      · rcases rests_next b _ x h with rfl | ⟨c, q, hx, hq, hb⟩
        · exact .inr hself
        · exact .inr ⟨c, q, hx, .inr (.inl hq), fun b' h => .inr (.inl (hb b' h))⟩
      · rcases rests_next p r x h with rfl | ⟨c, q, hx, hq, hb⟩
        · exact .inl rfl
        · exact .inr ⟨c, q, hx, .inr (.inr hq), fun b' h => .inr (.inr (hb b' h))⟩
  | .inc_ptr :: p, r, x, h | .dec_ptr :: p, r, x, h | .inc_val :: p, r, x, h
  | .dec_val :: p, r, x, h | .read :: p, r, x, h | .write :: p, r, x, h => by
      rw [rests_cons] at h ⊢
      · rcases h with h | h
        · exact .inr ⟨_, p ++ r, h, .inr (self_mem_rests p r), nofun⟩
        · rcases rests_next p r x h with rfl | ⟨c, q, hx, hq, hb⟩
          · exact .inl rfl
          · exact .inr ⟨c, q, hx, .inr hq, fun b' h => .inr (hb b' h)⟩
      all_goals exact nofun

variable {cells : Cells} {B : Nat}

/-- What the machine does when `p` is left and the head sees `a`. With no input, `,`
    stores what it stores at the end of the input. -/
def follow (cells : Cells) (B : Nat) (p : Program) (a : Fin (B + 1)) :
    Option (Program × TM0.Stmt (Fin (B + 1))) :=
  match p with
  | [] => none
  | .inc_ptr :: q => some (q, .move .right)
  | .dec_ptr :: q => some (q, .move .left)
  | .inc_val :: q => some (q, .write (Fin.ofNat (B + 1) (cells.incr a)))
  | .dec_val :: q => some (q, .write (Fin.ofNat (B + 1) (cells.decr a)))
  | .read :: q => some (q, .write (Fin.ofNat (B + 1) (cells.store 0)))
  | .write :: q => some (q, .write a)
  | .loop b :: q => if a.val = 0 then some (q, .write a) else some (b ++ .loop b :: q, .write a)

/-- The machine stays among the programs that can be left. -/
theorem follow_mem_rests {p x x' : Program} {a : Fin (B + 1)} {w : TM0.Stmt (Fin (B + 1))}
    (hx : x ∈ rests p []) (h : follow cells B x a = some (x', w)) : x' ∈ rests p [] := by
  rcases rests_next p [] x hx with rfl | ⟨c, q, rfl, hq, hb⟩
  · cases h
  · cases c with
    | loop b =>
        by_cases ha : a.val = 0
        · cases (if_pos ha).symm.trans h; exact hq
        · cases (if_neg ha).symm.trans h; exact hb b rfl
    | _ => cases h; exact hq

/-- The machine's tape is the one the pointer sees, and there is no input. -/
def Shows (s : State) (T : Tape (Fin (B + 1))) : Prop :=
  s.input = [] ∧ ∀ j, s.tape (s.ptr + j) = (T.nth j).val

/-- The tape after a move or a write. -/
def apply (w : TM0.Stmt (Fin (B + 1))) (T : Tape (Fin (B + 1))) : Tape (Fin (B + 1)) :=
  match w with
  | .move d => T.move d
  | .write a => T.write a

/-- The cells hold at most `B`, whatever is done to them without input. -/
structure Cells.Within (cells : Cells) (B : Nat) : Prop where
  /-- `+` stays within the bound. -/
  incr_le : ∀ n ≤ B, cells.incr n ≤ B
  /-- `-` stays within the bound. -/
  decr_le : ∀ n ≤ B, cells.decr n ≤ B
  /-- `,` at the end of the input stays within the bound. -/
  store_le : cells.store 0 ≤ B

/-- Bytes hold at most `255`. -/
theorem within_byte : Cells.byte.Within 255 where
  incr_le n _ := Nat.le_of_lt_succ (Nat.mod_lt (n + 1) (by decide))
  decr_le n _ := Nat.le_of_lt_succ (Nat.mod_lt (n + 255) (by decide))
  store_le := Nat.zero_le _

/-- A step of the program is a step of the machine. -/
theorem shows_step (hc : cells.Within B) {s : State} {T : Tape (Fin (B + 1))} (hs : Shows s T)
    (c : Instruction) (q : Program) : ∃ p' s' w, stepWith cells (c :: q) s = some (p', s') ∧
      follow cells B (c :: q) T.head = some (p', w) ∧ Shows s' (apply w T) := by
  rcases hs with ⟨hin, hs⟩
  have hcur : s.currentVal = T.head.val := by
    have h := hs 0
    rwa [Int.add_zero, Tape.nth_zero] at h
  -- Writing `v` under the pointer.
  have hput : ∀ v ≤ B, ∀ s' : State, s'.input = [] → s'.ptr = s.ptr →
      (∀ j, s'.tape j = if j = s.ptr then v else s.tape j) →
        Shows s' (apply (.write (Fin.ofNat (B + 1) v)) T) := by
    intro v hv s' hin' hptr htape
    refine ⟨hin', fun j => ?_⟩
    change _ = ((T.write _).nth j).val
    rw [Tape.write_nth, hptr, htape]
    by_cases hj : j = 0
    · rw [if_pos (by omega), if_pos hj]
      exact (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hv)).symm
    · rw [if_neg (by omega), if_neg hj, hs]
  have hsame : Shows s (apply (.write T.head) T) := by
    change Shows s (T.write T.head)
    rw [Tape.write_self]
    exact ⟨hin, hs⟩
  have hhead : T.head.val ≤ B := Nat.le_of_lt_succ T.head.2
  have hmod : ∀ f : Nat → Nat, ∀ j, (s.modifyCell f).tape j =
      if j = s.ptr then f T.head.val else s.tape j := fun f j => by
    change (if j = s.ptr then f (s.tape j) else s.tape j) = _
    split_ifs with hj
    · rw [hj, ← hcur]; rfl
    · rfl
  cases c with
  | inc_ptr =>
      refine ⟨_, _, _, rfl, rfl, hin, fun j => ?_⟩
      change s.tape (s.ptr + 1 + j) = ((T.move .right).nth j).val
      rw [Tape.move_right_nth, ← hs, show s.ptr + 1 + j = s.ptr + (j + 1) by omega]
  | dec_ptr =>
      refine ⟨_, _, _, rfl, rfl, hin, fun j => ?_⟩
      change s.tape (s.ptr - 1 + j) = ((T.move .left).nth j).val
      rw [Tape.move_left_nth, ← hs, show s.ptr - 1 + j = s.ptr + (j - 1) by omega]
  | inc_val => exact ⟨_, _, _, rfl, rfl, hput _ (hc.incr_le _ hhead) _ hin rfl (hmod _)⟩
  | dec_val => exact ⟨_, _, _, rfl, rfl, hput _ (hc.decr_le _ hhead) _ hin rfl (hmod _)⟩
  | read =>
      refine ⟨_, _, _, rfl, rfl, hput _ hc.store_le _ ?_ rfl fun j => ?_⟩
      · change s.input.tail = []
        rw [hin]; rfl
      · change (if j = s.ptr then cells.store (s.input.headD 0) else s.tape j) = _
        rw [hin]; rfl
  | write => exact ⟨_, _, _, rfl, rfl, hsame⟩
  | loop b =>
      by_cases h0 : T.head.val = 0
      · exact ⟨_, _, _, if_pos (hcur.trans h0), if_pos h0, hsame⟩
      · refine ⟨_, _, _, if_neg fun h => h0 (hcur.symm.trans h), (if_neg h0).trans ?_, hsame⟩
        rw [List.append_assoc]
        rfl

/-- A program with cells up to `B`, given its data on the tape, is a Turing machine
    with `B + 1` symbols. Both halt after the same number of steps, with the same
    tape. -/
theorem program_is_machine (hc : cells.Within B) (p : Program) :
    ∃ (k : Nat) (M : TM0.Machine (Fin (B + 1)) (Fin (k + 1))),
      ∀ (T : Tape (Fin (B + 1))) (s : State), Shows s T → ∀ n,
        (∀ t, RunsIn cells n (p, s) t → ∃ d, HaltsIn M n ⟨0, T⟩ d ∧ Shows t d.Tape) ∧
        ∀ d, HaltsIn M n ⟨0, T⟩ d → ∃ t, RunsIn cells n (p, s) t ∧ Shows t d.Tape := by
  classical
  have hp : p ∈ rests p [] := by
    have h := self_mem_rests p []
    rwa [List.append_nil] at h
  letI : Inhabited (rests p []) := ⟨⟨p, hp⟩⟩
  haveI : Finite (rests p []) := finite_rests p []
  rcases Binary.exists_numbering (rests p []) with ⟨k, g, hg⟩
  let M : TM0.Machine (Fin (B + 1)) (Fin (k + 1)) := fun q a =>
    (follow cells B (g.symm q).1 a).map fun c =>
      (if h : c.1 ∈ rests p [] then g ⟨c.1, h⟩ else 0, c.2)
  have hM : ∀ (x : rests p []) (T : Tape (Fin (B + 1))) (x' : Program) w
      (h : follow cells B x.1 T.head = some (x', w)),
      TM0.step M ⟨g x, T⟩ = some ⟨g ⟨x', follow_mem_rests x.2 h⟩, apply w T⟩ := by
    intro x T x' w h
    have h1 : M (g x) T.head = some (g ⟨x', follow_mem_rests x.2 h⟩, w) := by
      change (follow cells B (g.symm (g x)).1 T.head).map _ = _
      rw [Equiv.symm_apply_apply, h]
      exact congrArg (fun q => some (q, w)) (dif_pos (follow_mem_rests x.2 h))
    change (M (g x) T.head).map _ = _
    rw [h1]
    cases w <;> rfl
  have hstop : ∀ (x : rests p []) (T : Tape (Fin (B + 1))), x.1 = [] →
      TM0.step M ⟨g x, T⟩ = none := by
    intro x T h
    have h1 : M (g x) T.head = none := by
      change (follow cells B (g.symm (g x)).1 T.head).map _ = _
      rw [Equiv.symm_apply_apply, h]
      rfl
    change (M (g x) T.head).map _ = _
    rw [h1]
    rfl
  have key : ∀ (n : Nat) (x : rests p []) (T : Tape (Fin (B + 1))) (s : State), Shows s T →
      (∀ t, RunsIn cells n (x.1, s) t → ∃ d, HaltsIn M n ⟨g x, T⟩ d ∧ Shows t d.Tape) ∧
      ∀ d, HaltsIn M n ⟨g x, T⟩ d → ∃ t, RunsIn cells n (x.1, s) t ∧ Shows t d.Tape := by
    intro n
    induction n with
    | zero =>
        intro x T s hs
        rcases x with ⟨_ | ⟨c, q⟩, hx⟩
        · refine ⟨fun t h => ?_, fun d h => ?_⟩
          · cases h; exact ⟨_, .stop (hstop _ T rfl), hs⟩
          · cases h; exact ⟨s, .halt s, hs⟩
        · refine ⟨fun t h => ?_, fun d h => ?_⟩
          · cases h
          · rcases shows_step hc hs c q with ⟨p', s', w, _, hf, _⟩
            cases h with
            | stop h => cases (hM ⟨_, hx⟩ T p' w hf).symm.trans h
    | succ n ih =>
        intro x T s hs
        rcases x with ⟨_ | ⟨c, q⟩, hx⟩
        · refine ⟨fun t h => ?_, fun d h => ?_⟩
          · cases h with | step h _ => cases h
          · cases h with | step h _ => cases (hstop ⟨[], hx⟩ T rfl).symm.trans h
        · rcases shows_step hc hs c q with ⟨p', s', w, hst, hf, hs'⟩
          have hm := hM ⟨_, hx⟩ T p' w hf
          have h' := ih ⟨p', follow_mem_rests hx hf⟩ (apply w T) s' hs'
          refine ⟨fun t h => ?_, fun d h => ?_⟩
          · cases h with
            | step h hr =>
                cases hst.symm.trans h
                exact (h'.1 t hr).imp fun _ h => ⟨.step hm h.1, h.2⟩
          · cases h with
            | step h hr =>
                cases hm.symm.trans h
                exact (h'.2 d hr).imp fun _ h => ⟨.step hst h.1, h.2⟩
  refine ⟨k, M, fun T s hs n => ?_⟩
  have h := key n ⟨p, hp⟩ T s hs
  rwa [show g ⟨p, hp⟩ = 0 from hg] at h

end LeanBF
