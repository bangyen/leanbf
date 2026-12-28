/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Ring
import LeanBF.Theory.Interpreter

/-!
# A Step on a Ring Is Primitive Recursive

The counterpart of `Theory.Interpreter` for a ring of cells: states are
numbered, and one step of any program is a primitive recursive function.

## Main definitions

* `RingState.equivFields`: A state as a tuple of its fields.
* `RingState.stepCons`: One step on a nonempty program, by the command's
  number.
* `RingState.advance`: One step, standing still once halted.

## Theorems

* `ring_mk_primrec`: A state is built from its fields.
* `ring_ptr_primrec`: Reading the pointer.
* `ring_tape_primrec`: Reading the tape.
* `ring_input_primrec`: Reading the input left.
* `ring_output_primrec`: Reading the output so far.
* `list_set_primrec`: Replacing one entry of a list.
* `ring_cell_primrec`: Reading the current cell.
* `blank_primrec`: Setting up a blank ring.
* `ring_step_cons`: `stepCons` is the machine's step.
* `ring_stepCons_primrec`: The step on a nonempty program.
* `ring_step_primrec`: The step on any program.
* `ring_advance_primrec`: The step that stands still once halted.
-/

namespace LeanBF

open Encodable

namespace RingState

/-- A state as a tuple of its fields. -/
def equivFields : RingState ≃ Nat × List Nat × List Nat × List Nat where
  toFun s := (s.ptr, s.tape, s.input, s.output)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable RingState := Primcodable.ofEquiv _ equivFields

/-- A state is built from its fields. -/
theorem ring_mk_primrec {α : Type} [Primcodable α] {p : α → Nat} {t i o : α → List Nat}
    (hp : Primrec p) (ht : Primrec t) (hi : Primrec i) (ho : Primrec o) :
    Primrec fun a => (⟨p a, t a, i a, o a⟩ : RingState) :=
  (Primrec.of_equiv_symm (e := equivFields)).comp (hp.pair (ht.pair (hi.pair ho)))

/-- Reading the pointer. -/
theorem ring_ptr_primrec : Primrec RingState.ptr :=
  Primrec.fst.comp (Primrec.of_equiv (e := equivFields))

/-- Reading the tape. -/
theorem ring_tape_primrec : Primrec RingState.tape :=
  (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e := equivFields))

/-- Reading the input left. -/
theorem ring_input_primrec : Primrec RingState.input :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp (Primrec.of_equiv (e := equivFields))

/-- Reading the output so far. -/
theorem ring_output_primrec : Primrec RingState.output :=
  (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp (Primrec.of_equiv (e := equivFields))

/-- Replacing one entry of a list is primitive recursive. -/
theorem list_set_primrec {α : Type} [Primcodable α] {l : α → List Nat} {n v : α → Nat}
    (hl : Primrec l) (hn : Primrec n) (hv : Primrec v) :
    Primrec fun a => (l a).set (n a) (v a) := by
  have hentry : Primrec₂ fun (a : α) (i : Nat) => if i = n a then v a else (l a).getD i 0 :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (hn.comp Primrec.fst)) (hv.comp Primrec.fst)
      ((Primrec.list_getD 0).comp (hl.comp Primrec.fst) Primrec.snd)
  refine (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hl))
    hentry).of_eq fun a => ?_
  refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
  · rw [List.length_map, List.length_range, List.length_set]
  · have hi : i < (l a).length := by rwa [List.length_set] at h₂
    rw [List.getElem_map, List.getElem_range, List.getElem_set,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact if_congr eq_comm rfl rfl

/-- Reading the current cell. -/
theorem ring_cell_primrec : Primrec RingState.cell :=
  (Primrec.list_getD 0).comp ring_tape_primrec ring_ptr_primrec

/-- Setting up a blank ring, with its size and the input both arguments. -/
theorem blank_primrec : Primrec₂ blank := by
  have htape : Primrec fun a : Nat × List Nat => List.replicate a.1 0 :=
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst) (Primrec.const 0).to₂).of_eq
      fun a => by rw [List.map_const', List.length_range]
  exact ring_mk_primrec (Primrec.const 0) htape Primrec.snd (Primrec.const [])

/-- One step on a nonempty program. The command is told apart by its number,
    so each branch is a condition on a natural number. -/
def stepCons (cells : Cells) (i : Instruction) (rest : Program) (s : RingState) :
    Program × RingState :=
  if encode i = 0 then (rest, s.moveRight)
  else if encode i = 1 then (rest, s.moveLeft)
  else if encode i = 2 then (rest, s.setCell (cells.incr s.cell))
  else if encode i = 3 then (rest, s.setCell (cells.decr s.cell))
  else if encode i = 4 then
    (rest, { s.setCell (cells.store (s.input.headD 0)) with input := s.input.tail })
  else if encode i = 5 then (rest, { s with output := s.cell :: s.output })
  else if s.cell = 0 then (rest, s)
  else (loopBody i ++ i :: rest, s)

/-- `stepCons` is the machine's step. -/
theorem ring_step_cons (cells : Cells) (i : Instruction) (rest : Program) (s : RingState) :
    stepWith cells (i :: rest) s = some (stepCons cells i rest s) := by
  unfold stepCons
  rw [encode_instr]
  cases i with
  | loop body =>
      rw [encodeInstr, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), stepWith, loopBody]
      by_cases h : s.cell = 0
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, List.append_assoc, List.singleton_append]
  | _ => rfl

/-- The step on a nonempty program is primitive recursive, with the program
    and the state both arguments. -/
theorem ring_stepCons_primrec {cells : Cells} (h : cells.IsPrimrec) :
    Primrec fun a : (Instruction × Program) × RingState =>
      stepCons cells a.1.1 a.1.2 a.2 := by
  have hi : Primrec fun a : (Instruction × Program) × RingState => a.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hr : Primrec fun a : (Instruction × Program) × RingState => a.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hs : Primrec fun a : (Instruction × Program) × RingState => a.2 := Primrec.snd
  have hop : ∀ k : Nat, PrimrecPred
      fun a : (Instruction × Program) × RingState => encode a.1.1 = k :=
    fun k => Primrec.eq.comp (Primrec.encode.comp hi) (Primrec.const k)
  have hp := ring_ptr_primrec.comp hs
  have ht := ring_tape_primrec.comp hs
  have hc := ring_cell_primrec.comp hs
  have hin := ring_input_primrec.comp hs
  have hout := ring_output_primrec.comp hs
  have hlen := Primrec.list_length.comp ht
  refine Primrec.ite (hop 0) (hr.pair ?_) <| Primrec.ite (hop 1) (hr.pair ?_) <|
    Primrec.ite (hop 2) (hr.pair ?_) <| Primrec.ite (hop 3) (hr.pair ?_) <|
    Primrec.ite (hop 4) (hr.pair ?_) <| Primrec.ite (hop 5) (hr.pair ?_) <|
    Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (hr.pair hs) <|
    (Primrec.list_append.comp (loopBody_primrec.comp hi)
      (Primrec.list_cons.comp hi hr)).pair hs
  · exact ring_mk_primrec (Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp hp) hlen)
      (Primrec.succ.comp hp) (Primrec.const 0)) ht hin hout
  · exact ring_mk_primrec (Primrec.ite (Primrec.eq.comp hp (Primrec.const 0))
      (Primrec.pred.comp hlen) (Primrec.pred.comp hp)) ht hin hout
  · exact ring_mk_primrec hp (list_set_primrec ht hp (h.incr.comp hc)) hin hout
  · exact ring_mk_primrec hp (list_set_primrec ht hp (h.decr.comp hc)) hin hout
  · exact ring_mk_primrec hp (list_set_primrec ht hp (h.store.comp (headD_primrec.comp hin)))
      (Primrec.list_tail.comp hin) hout
  · exact ring_mk_primrec hp ht hin (Primrec.list_cons.comp hc hout)

/-- One step of any program from any state on a ring is primitive
    recursive. -/
theorem ring_step_primrec {cells : Cells} (hc : cells.IsPrimrec) :
    Primrec₂ (stepWith cells) := by
  have h : Primrec₂ fun (c : Program × RingState) (b : Instruction × Program) =>
      some (stepCons cells b.1 b.2 c.2) :=
    Primrec.option_some.comp
      ((ring_stepCons_primrec hc).comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
  refine (Primrec.list_casesOn Primrec.fst (Primrec.const none) h).of_eq fun c => ?_
  rcases c with ⟨p, s⟩
  cases p with
  | nil => rfl
  | cons i rest => exact (ring_step_cons cells i rest s).symm

/-- One step on a configuration, leaving a halted one where it is. -/
def advance (cells : Cells) (c : Program × RingState) : Program × RingState :=
  (stepWith cells c.1 c.2).getD c

/-- The step that stands still once halted is primitive recursive. -/
theorem ring_advance_primrec {cells : Cells} (h : cells.IsPrimrec) :
    Primrec (advance cells) :=
  Primrec.option_getD.comp ((ring_step_primrec h).comp Primrec.fst Primrec.snd) Primrec.id

end RingState

end LeanBF
