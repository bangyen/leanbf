/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Encoding
import LeanBF.Theory.FinState

/-!
# Running a Program Is Primitive Recursive

With programs numbered by `Theory.Encoding` and the tape finite, a whole
configuration is a number, and one step of the machine is a function on
numbers. This module proves that function primitive recursive, and with it
running for a bounded number of steps.

The program is an argument here, not a parameter fixed in advance, so these
are statements about an interpreter: one primitive recursive function runs
every Brainfuck program.

## Main definitions

* `finStateEquiv`: A finite state as a tuple of its fields.
* `stepCons`: One step on a nonempty program, by the command's number.
* `advance`: One step on a configuration, standing still once halted.

## Theorems

* `int_succ_primrec`: Adding one to an integer is primitive recursive.
* `int_pred_primrec`: Subtracting one is too.
* `headD_primrec`: So is reading the front of a list, or `0`.
* `finState_mk_primrec`: A state is built from its fields.
* `ptr_primrec`: Reading the pointer.
* `left_primrec`: Reading the cells on the left.
* `cell_primrec`: Reading the current cell.
* `right_primrec`: Reading the cells on the right.
* `input_primrec`: Reading the input left.
* `output_primrec`: Reading the output so far.
* `ofInput_primrec`: Setting up a blank tape.
* `step_cons`: `stepCons` is the machine's step.
* `stepCons_primrec`: The step on a nonempty program.
* `finStep_primrec`: The step on any program.
* `advance_primrec`: The step that stands still once halted.
* `runWithin_eq_iterate`: A bounded run is the step iterated.
* `runWithin_primrec`: Running any program within any bound.
-/

namespace LeanBF

open Encodable

/-- Adding one to an integer is primitive recursive. Mathlib numbers `n` as
    `2 * n` and `-(n + 1)` as `2 * n + 1`. -/
theorem int_succ_primrec : Primrec fun z : Int => z + 1 := by
  apply Primrec.encode_iff.mp
  have he : Primrec (encode : Int → Nat) := Primrec.encode
  refine (Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp he (Primrec.const 2)) (Primrec.const 0))
    (Primrec.nat_add.comp he (Primrec.const 2))
    (Primrec.nat_sub.comp he (Primrec.const 2))).of_eq fun z => ?_
  match z with
  | .ofNat n =>
      change (if 2 * n % 2 = 0 then 2 * n + 2 else 2 * n - 2) = 2 * (n + 1)
      rw [if_pos (by omega)]
      omega
  | .negSucc 0 => rfl
  | .negSucc (n + 1) =>
      rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega]
      change (if (2 * (n + 1) + 1) % 2 = 0 then 2 * (n + 1) + 1 + 2
        else 2 * (n + 1) + 1 - 2) = 2 * n + 1
      rw [if_neg (by omega)]
      omega

/-- Subtracting one from an integer is primitive recursive. -/
theorem int_pred_primrec : Primrec fun z : Int => z - 1 := by
  apply Primrec.encode_iff.mp
  have he : Primrec (encode : Int → Nat) := Primrec.encode
  refine (Primrec.ite (Primrec.eq.comp he (Primrec.const 0)) (Primrec.const 1)
    (Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp he (Primrec.const 2)) (Primrec.const 0))
      (Primrec.nat_sub.comp he (Primrec.const 2))
      (Primrec.nat_add.comp he (Primrec.const 2)))).of_eq fun z => ?_
  match z with
  | .ofNat 0 => rfl
  | .ofNat (n + 1) =>
      have h : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
      refine Eq.trans ?_ (congrArg encode h).symm
      change (if 2 * (n + 1) = 0 then 1 else if 2 * (n + 1) % 2 = 0 then 2 * (n + 1) - 2
        else 2 * (n + 1) + 2) = 2 * n
      rw [if_neg (by omega), if_pos (by omega)]
      omega
  | .negSucc n =>
      rw [show Int.negSucc n - 1 = Int.negSucc (n + 1) by omega]
      change (if 2 * n + 1 = 0 then 1 else if (2 * n + 1) % 2 = 0 then 2 * n + 1 - 2
        else 2 * n + 1 + 2) = 2 * (n + 1) + 1
      rw [if_neg (by omega), if_neg (by omega)]
      omega

/-- Reading the front of a list, or `0` if it is empty. -/
theorem headD_primrec : Primrec fun l : List Nat => l.headD 0 :=
  ((Primrec.list_getD 0).comp Primrec.id (Primrec.const 0)).of_eq fun l => by
    cases l <;> rfl

/-- A finite state as a tuple of its fields. -/
def finStateEquiv :
    FinState ≃ Int × List Nat × Nat × List Nat × List Nat × List Nat where
  toFun s := (s.ptr, s.left, s.cell, s.right, s.input, s.output)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable FinState := Primcodable.ofEquiv _ finStateEquiv

/-- A state is built from its fields. -/
theorem finState_mk_primrec {α : Type} [Primcodable α] {p : α → Int} {c : α → Nat}
    {l r i o : α → List Nat} (hp : Primrec p) (hl : Primrec l) (hc : Primrec c)
    (hr : Primrec r) (hi : Primrec i) (ho : Primrec o) :
    Primrec fun a => (⟨p a, l a, c a, r a, i a, o a⟩ : FinState) :=
  (Primrec.of_equiv_symm (e := finStateEquiv)).comp
    (hp.pair (hl.pair (hc.pair (hr.pair (hi.pair ho)))))

/-- Reading the pointer. -/
theorem ptr_primrec : Primrec FinState.ptr :=
  Primrec.fst.comp (Primrec.of_equiv (e := finStateEquiv))

/-- Reading the cells on the left. -/
theorem left_primrec : Primrec FinState.left :=
  (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e := finStateEquiv))

/-- Reading the current cell. -/
theorem cell_primrec : Primrec FinState.cell :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp
    (Primrec.of_equiv (e := finStateEquiv))

/-- Reading the cells on the right. -/
theorem right_primrec : Primrec FinState.right :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp
    (Primrec.of_equiv (e := finStateEquiv))

/-- Reading the input left. -/
theorem input_primrec : Primrec FinState.input :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp
    (Primrec.of_equiv (e := finStateEquiv))

/-- Reading the output so far. -/
theorem output_primrec : Primrec FinState.output :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp
    (Primrec.of_equiv (e := finStateEquiv))

/-- Setting up a blank tape with a given input. -/
theorem ofInput_primrec : Primrec FinState.ofInput :=
  finState_mk_primrec (Primrec.const 0) (Primrec.const []) (Primrec.const 0)
    (Primrec.const []) Primrec.id (Primrec.const [])

/-- One step on a nonempty program. The command is told apart by its number,
    so each branch is a condition on a natural number. -/
def stepCons (i : Instruction) (rest : Program) (s : FinState) : Program × FinState :=
  if encode i = 0 then (rest, s.moveRight)
  else if encode i = 1 then (rest, s.moveLeft)
  else if encode i = 2 then (rest, s.setCell (s.cell + 1))
  else if encode i = 3 then (rest, s.setCell (s.cell - 1))
  else if encode i = 4 then
    (rest, { s.setCell (s.input.headD 0) with input := s.input.tail })
  else if encode i = 5 then (rest, { s with output := s.cell :: s.output })
  else if s.cell = 0 then (rest, s)
  else (loopBody i ++ i :: rest, s)

/-- `stepCons` is the machine's step. -/
theorem step_cons (i : Instruction) (rest : Program) (s : FinState) :
    FinState.step (i :: rest) s = some (stepCons i rest s) := by
  unfold stepCons
  rw [encode_instr]
  cases i with
  | loop body =>
      rw [encodeInstr, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), FinState.step,
        FinState.stepWith, loopBody]
      by_cases h : s.cell = 0
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, List.append_assoc, List.singleton_append]
  | _ => rfl

/-- The step on a nonempty program is primitive recursive, with the program
    and the state both arguments. -/
theorem stepCons_primrec :
    Primrec fun a : (Instruction × Program) × FinState => stepCons a.1.1 a.1.2 a.2 := by
  have hi : Primrec fun a : (Instruction × Program) × FinState => a.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hr : Primrec fun a : (Instruction × Program) × FinState => a.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hs : Primrec fun a : (Instruction × Program) × FinState => a.2 := Primrec.snd
  have hop : ∀ k : Nat, PrimrecPred
      fun a : (Instruction × Program) × FinState => encode a.1.1 = k :=
    fun k => Primrec.eq.comp (Primrec.encode.comp hi) (Primrec.const k)
  have hp := ptr_primrec.comp hs
  have hl := left_primrec.comp hs
  have hc := cell_primrec.comp hs
  have hri := right_primrec.comp hs
  have hin := input_primrec.comp hs
  have hout := output_primrec.comp hs
  refine Primrec.ite (hop 0) (hr.pair ?_) <| Primrec.ite (hop 1) (hr.pair ?_) <|
    Primrec.ite (hop 2) (hr.pair ?_) <| Primrec.ite (hop 3) (hr.pair ?_) <|
    Primrec.ite (hop 4) (hr.pair ?_) <| Primrec.ite (hop 5) (hr.pair ?_) <|
    Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (hr.pair hs) <|
    (Primrec.list_append.comp (loopBody_primrec.comp hi)
      (Primrec.list_cons.comp hi hr)).pair hs
  · exact finState_mk_primrec (int_succ_primrec.comp hp) (Primrec.list_cons.comp hc hl)
      (headD_primrec.comp hri) (Primrec.list_tail.comp hri) hin hout
  · exact finState_mk_primrec (int_pred_primrec.comp hp) (Primrec.list_tail.comp hl)
      (headD_primrec.comp hl) (Primrec.list_cons.comp hc hri) hin hout
  · exact finState_mk_primrec hp hl (Primrec.succ.comp hc) hri hin hout
  · exact finState_mk_primrec hp hl (Primrec.pred.comp hc) hri hin hout
  · exact finState_mk_primrec hp hl (headD_primrec.comp hin) hri
      (Primrec.list_tail.comp hin) hout
  · exact finState_mk_primrec hp hl hc hri hin (Primrec.list_cons.comp hc hout)

/-- One step of any program from any finite state is primitive recursive. -/
theorem finStep_primrec : Primrec₂ FinState.step := by
  have h : Primrec₂ fun (c : Program × FinState) (b : Instruction × Program) =>
      some (stepCons b.1 b.2 c.2) :=
    Primrec.option_some.comp
      (stepCons_primrec.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
  refine (Primrec.list_casesOn Primrec.fst (Primrec.const none) h).of_eq fun c => ?_
  rcases c with ⟨p, s⟩
  cases p with
  | nil => rfl
  | cons i rest => exact (step_cons i rest s).symm

/-- One step on a configuration, leaving a halted one where it is. -/
def advance (c : Program × FinState) : Program × FinState :=
  (FinState.step c.1 c.2).getD c

/-- The step that stands still once halted is primitive recursive. -/
theorem advance_primrec : Primrec advance :=
  Primrec.option_getD.comp (finStep_primrec.comp Primrec.fst Primrec.snd) Primrec.id

/-- A bounded run is `advance` iterated, read off if the program is spent. -/
theorem runWithin_eq_iterate : ∀ (n : Nat) (prog : Program) (s : FinState),
    FinState.runWithin n prog s =
      if (advance^[n] (prog, s)).1 = [] then some (advance^[n] (prog, s)).2 else none
  | n, [], s => by
      rw [Function.iterate_fixed (show advance ([], s) = ([], s) from rfl) n, if_pos rfl]
      cases n <;> rfl
  | 0, i :: rest, s => (if_neg (List.cons_ne_nil i rest)).symm
  | n + 1, i :: rest, s => by
      have hadv : advance (i :: rest, s) = stepCons i rest s := by
        unfold advance
        rw [step_cons, Option.getD_some]
      rw [Function.iterate_succ_apply, hadv, FinState.runWithin, step_cons]
      exact runWithin_eq_iterate n _ _

/-- Running any program from any finite state, for any bound, is one
    primitive recursive function. -/
theorem runWithin_primrec :
    Primrec fun a : Nat × Program × FinState => FinState.runWithin a.1 a.2.1 a.2.2 := by
  have hiter : Primrec fun a : Nat × Program × FinState => advance^[a.1] a.2 :=
    Primrec.nat_iterate Primrec.fst Primrec.snd (advance_primrec.comp Primrec.snd)
  exact (Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp hiter) (Primrec.const []))
    (Primrec.option_some.comp (Primrec.snd.comp hiter))
    (Primrec.const none)).of_eq fun a => (runWithin_eq_iterate a.1 a.2.1 a.2.2).symm

end LeanBF
