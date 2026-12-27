/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Interpreter
import LeanBF.Theory.Undecidable

/-!
# Brainfuck Computes Exactly the Computable Functions

`brainfuck_computes` turns every `Nat.Partrec` function into a program. This
module proves the converse, so the two notions of computation coincide.

The converse is a search. `runWithin` is a primitive recursive function of
the program, the input and a step bound, so trying every bound in turn is
`Nat.Partrec`, and it finds a halting run exactly when there is one. The
program stays an argument throughout, so `evalProg` is one function that runs
every program.

That also settles halting for programs in general.
`brainfuck_input_halting_undecidable` fixes a program and varies its input;
here the program is part of the question. Halting is semidecidable, since the
search finds a halting run if there is one, and it is not decidable, since a
decision for all programs would give one for that fixed program.

## Main definitions

* `evalProg`: What a program outputs from a blank tape, if it halts.
* `singletonVal`: The value in a one-element output.
* `ComputesFun`: A program computes a function, value for value.

## Theorems

* `mem_evalProg_iff`: `evalProg` returns the outputs of halting runs.
* `evalProg_dom_iff`: It is defined exactly when the program halts.
* `evalProg_partrec`: One `Partrec` function runs every program.
* `singletonVal_eq_some_iff`: The one-element outputs, and their values.
* `singletonVal_primrec`: Reading that value is primitive recursive.
* `partrec_of_outputs`: A function read off a program's output is computable.
* `partrec_iff_computesFun`: Brainfuck computes exactly these functions.
* `halting_semidecidable`: Halting, over all programs and inputs, is
  recursively enumerable.
* `halting_undecidable`: It is not decidable.
-/

namespace LeanBF

/-- What a program outputs when run from a blank tape on the given input,
    latest first; undefined if it does not halt. It tries each step bound in
    turn. -/
def evalProg (p : Program) (l : List Nat) : Part (List Nat) :=
  Nat.rfindOpt fun n => (FinState.runWithin n p (FinState.ofInput l)).map FinState.output

/-- `evalProg` returns exactly the outputs of halting runs. -/
theorem mem_evalProg_iff (p : Program) (l out : List Nat) :
    out ∈ evalProg p l ↔
      ∃ t, RunsTo (p, { State.mkEmpty with input := l }) t ∧ t.output = out := by
  -- Whatever the search returns is some halting run's output.
  have hsound : ∀ o ∈ evalProg p l,
      ∃ t, RunsTo (p, { State.mkEmpty with input := l }) t ∧ t.output = o := by
    intro o ho
    rcases Nat.rfindOpt_spec ho with ⟨n, hn⟩
    rcases Option.map_eq_some_iff.mp hn with ⟨u, hu, hout⟩
    exact ⟨u.toState, (FinState.runsTo_ofInput_iff p l _).mpr ⟨n, u, hu, rfl⟩, hout⟩
  refine ⟨hsound out, ?_⟩
  rintro ⟨t, ht, hout⟩
  rcases (FinState.runsTo_ofInput_iff p l t).mp ht with ⟨n, u, hu, _⟩
  have hdom : (evalProg p l).Dom :=
    Nat.rfindOpt_dom.mpr ⟨n, u.output, Option.map_eq_some_iff.mpr ⟨u, hu, rfl⟩⟩
  -- The run is unique, so the search returns this output and no other.
  rcases Part.dom_iff_mem.mp hdom with ⟨o, ho⟩
  rcases hsound o ho with ⟨t', ht', hout'⟩
  rw [runsTo_deterministic _ _ _ ht' ht, hout] at hout'
  rw [hout']
  exact ho

/-- `evalProg` is defined exactly when the program halts. -/
theorem evalProg_dom_iff (p : Program) (l : List Nat) :
    (evalProg p l).Dom ↔ halts p { State.mkEmpty with input := l } := by
  rw [halts_iff_exists_runsTo, Part.dom_iff_mem]
  constructor
  · rintro ⟨out, hout⟩
    rcases (mem_evalProg_iff p l out).mp hout with ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t.output, (mem_evalProg_iff p l _).mpr ⟨t, ht, rfl⟩⟩

/-- One `Partrec` function runs every program on every input. -/
theorem evalProg_partrec : Partrec₂ evalProg := by
  have hrun : Primrec fun a : (Program × List Nat) × Nat =>
      FinState.runWithin a.2 a.1.1 (FinState.ofInput a.1.2) :=
    runWithin_primrec.comp (Primrec.snd.pair ((Primrec.fst.comp Primrec.fst).pair
      (ofInput_primrec.comp (Primrec.snd.comp Primrec.fst))))
  exact Partrec.rfindOpt
    (Primrec.option_map hrun (output_primrec.comp Primrec.snd).to₂).to_comp

/-- The value in a one-element output, and nothing for any other output. -/
def singletonVal (out : List Nat) : Option Nat :=
  if out.tail = [] then out.head? else none

/-- `singletonVal` returns `x` exactly on `[x]`. -/
theorem singletonVal_eq_some_iff (out : List Nat) (x : Nat) :
    singletonVal out = some x ↔ out = [x] := by
  match out with
  | [] => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | [y] => exact ⟨fun h => congrArg (fun z => [z]) (Option.some.inj h),
      fun h => congrArg some (List.singleton_inj.mp h)⟩
  | _ :: _ :: _ => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

/-- Reading the value in a one-element output is primitive recursive. -/
theorem singletonVal_primrec : Primrec singletonVal :=
  Primrec.ite (Primrec.eq.comp Primrec.list_tail (Primrec.const []))
    Primrec.list_head? (Primrec.const none)

/-- The program `B` computes `f`: from a blank tape with `n` as its only
    input, it halts exactly when `f n` is defined, and it outputs `[x]`
    exactly when `f n` is `x`. -/
def ComputesFun (B : Program) (f : Nat →. Nat) : Prop :=
  ∀ n : Nat,
    (halts B { State.mkEmpty with input := [n] } ↔ (f n).Dom) ∧
    ∀ x, (∃ t, RunsTo (B, { State.mkEmpty with input := [n] }) t ∧
        t.output = [x]) ↔ x ∈ f n

/-- A function whose values are what some program outputs is `Nat.Partrec`.
    Only the outputs matter: the program may halt with some other output where
    the function is undefined. -/
theorem partrec_of_outputs (B : Program) (f : Nat →. Nat)
    (h : ∀ n x, (∃ t, RunsTo (B, { State.mkEmpty with input := [n] }) t ∧
      t.output = [x]) ↔ x ∈ f n) : Nat.Partrec f := by
  have hinput : Computable fun n : Nat => [n] :=
    (Primrec.list_cons.comp Primrec.id (Primrec.const [])).to_comp
  have heval : Partrec fun n : Nat => evalProg B [n] :=
    evalProg_partrec.comp (Computable.const B) hinput
  have hval : Partrec₂ fun (_ : Nat) (out : List Nat) => (singletonVal out : Part Nat) :=
    (singletonVal_primrec.to_comp.comp Computable.snd).ofOption
  refine Partrec.nat_iff.mp ((heval.bind hval).of_eq fun n => Part.ext fun x => ?_)
  rw [← h n x, ← mem_evalProg_iff, Part.mem_bind_iff]
  constructor
  · rintro ⟨out, hout, hx⟩
    rw [← (singletonVal_eq_some_iff out x).mp (Part.mem_ofOption.mp hx)]
    exact hout
  · exact fun hout =>
      ⟨[x], hout, Part.mem_ofOption.mpr ((singletonVal_eq_some_iff [x] x).mpr rfl)⟩

/-- Brainfuck computes exactly the `Nat.Partrec` functions. -/
theorem partrec_iff_computesFun (f : Nat →. Nat) :
    Nat.Partrec f ↔ ∃ B : Program, ComputesFun B f :=
  ⟨brainfuck_computes, fun ⟨B, hB⟩ => partrec_of_outputs B f fun n => (hB n).2⟩

/-- Halting is semidecidable: over all programs and inputs, it is recursively
    enumerable. -/
theorem halting_semidecidable :
    REPred fun c : Program × List Nat => halts c.1 { State.mkEmpty with input := c.2 } :=
  (Partrec.dom_re evalProg_partrec).of_eq fun c => evalProg_dom_iff c.1 c.2

/-- Halting is undecidable: no computable predicate decides, of a program and
    an input, whether the program halts on it from a blank tape. -/
theorem halting_undecidable :
    ¬ ComputablePred fun c : Program × List Nat =>
      halts c.1 { State.mkEmpty with input := c.2 } := by
  rintro ⟨hdec, hcomp⟩
  rcases brainfuck_input_halting_undecidable with ⟨B, hB⟩
  -- Fixing the program would decide the one that cannot be decided.
  have hinput : Computable fun n : Nat => (B, [n]) :=
    ((Primrec.const B).pair (Primrec.list_cons.comp Primrec.id (Primrec.const []))).to_comp
  exact hB ⟨fun n => hdec (B, [n]), hcomp.comp hinput⟩

end LeanBF
