/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Displacement
import LeanBF.Theory.Loader
import LeanBF.Theory.Packing
import LeanBF.Theory.Printer
import LeanBF.Theory.Simulate
import LeanBF.Theory.Universal
import LeanBF.Theory.WriteFree
import Mathlib.Computability.Halting

/-!
# Brainfuck Computes, and Its Halting Is Undecidable

Joining the three reductions into one program.

Each piece was proved on its own terms. `machine_computes` gives a register
machine for any `Nat.Partrec` function; `compile_halts_iff` compiles any
register machine down to two counters; and `runsTo_toMinsky_iff` reads a
two-register program as a Minsky machine. This module composes them, for a
fixed function `f` and an argument `n` that varies: the Minsky program starts
on `(2 ^ n, 0)`, halts exactly when `f n` is defined, and ends on `2 ^ x` for
the value `x`.

Running a recursive code on an argument is itself such a function, so each
layer's universal program is an instance rather than a separate argument.
Its halting on `Nat.pair c n` is equivalent to code `c` halting on `n`, and
Mathlib's `ComputablePred.halting_problem` says no computable predicate
decides that.

The compiled program expects its counter already on the tape, as a power of
two. Prefixing `loadPower` (`Theory.Loader`) reads the exponent from the input
and computes the power, so the same results hold from a blank tape with an
ordinary number as the only input.

Suffixing `printLog` (`Theory.Printer`) does the same for the value, which
the compiled program leaves on the tape as a power of two. The compiled
program itself contains no `.` (`Theory.WriteFree`), so what is printed is
the whole output. The result is `brainfuck_computes`: for every `Nat.Partrec`
 `f`, a Brainfuck program that reads `n` and writes `f n`.

## Theorems

* `minsky_computes`: A Minsky machine for every `Nat.Partrec` function.
* `universal_minsky`: A Minsky machine whose halting decides any code's.
* `brainfuck_computes_tape`: A Brainfuck program for every `Nat.Partrec`
  function, from an encoded tape to an encoded tape.
* `universal_brainfuck`: A Brainfuck program whose halting decides any
  code's.
* `brainfuck_computes`: For every `Nat.Partrec` function, a Brainfuck
  program that reads the argument and writes the value.
* `brainfuck_computes_within`: The same, using only 17 cells.
* `universal_brainfuck_prints`: One Brainfuck program that reads a code and
  its argument and writes the code's result.
* `halting_problem_nat`: The halting problem, over code numbers.
* `brainfuck_halting_undecidable`: Brainfuck halting is undecidable.
* `frame_loadPower`: The loader stays within the same cells.
* `frame_printLog`: So does the printer.
* `brainfuck_computes_input`: The same from a blank tape, reading input.
* `universal_brainfuck_input`: The universal program, from a blank tape.
* `brainfuck_input_halting_undecidable`: Halting is undecidable from a blank
  tape, with only the input varying.
-/

namespace LeanBF

namespace Register

/-- A Minsky machine for every `Nat.Partrec` function: started on
    `(2 ^ n, 0)` it halts exactly when `f n` is defined, and then holds
    `2 ^ x` for the value `x`, with the second counter empty. -/
theorem minsky_computes {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ (M : LeanBF.Minsky.Program), ∀ (n : Nat),
    ((∃ u, LeanBF.Minsky.RunsTo M { pc := 0, c1 := 2 ^ n, c2 := 0 } u) ↔
      (f n).Dom) ∧
    ∀ x ∈ f n,
      ∃ u, LeanBF.Minsky.RunsTo M { pc := 0, c1 := 2 ^ n, c2 := 0 } u ∧
        u.c1 = 2 ^ x ∧ u.c2 = 0 := by
  rcases machine_computes hf with ⟨U, hU⟩
  rcases exists_mentionsBelow U with ⟨R, hR⟩
  refine ⟨toMinsky (compile U), fun n => ?_⟩
  -- The universal machine's start state is the packing layer's, written out.
  have hstate : ({ pc := 0, regs := fun i => if i = 0 then n else 0 } : State)
      = loopState n 0 := by
    refine State.ext rfl (funext fun q => ?_)
    simp only [loopState]
    by_cases hq : q = 0
    · rw [if_pos hq, if_pos hq]
    · rw [if_neg hq, if_neg hq]
      by_cases hq1 : q = 1
      · rw [if_pos hq1]
      · rw [if_neg hq1]
  have hmax : MentionsBelow U (max R 1) := fun i hi => by
    have := hR i hi
    cases hc : U[i] with
    | inc r next => rw [hc] at this; simp only [instrMentionsBelow] at this ⊢; omega
    | jzdec r z nz => rw [hc] at this; simp only [instrMentionsBelow] at this ⊢; omega
    | halt => simp only [instrMentionsBelow]
  constructor
  · rw [minsky_halts_iff U (max R 1) hmax (by omega) n, hstate]
    exact (hU n).1
  · intro x hx
    rcases (hU n).2 x hx with ⟨v, hv, hregs⟩
    rw [← hstate] at hv
    rcases minsky_runsTo_packed U (max R 1) hmax (by omega) _ v hv with ⟨u, hu, hc1, hc2⟩
    refine ⟨u, hu, ?_, hc2⟩
    rw [hc1, hregs]
    exact packRange_init x (max R 1) (by omega)

/-- A single Minsky program whose halting decides every recursive
    code's halting.

    The program is fixed; only the starting counter varies, and it varies as
    `2 ^ Nat.pair c n` — a computable function of the code and the input,
    which is what makes this a reduction rather than merely an
    equivalence. -/
theorem universal_minsky : ∃ (M : LeanBF.Minsky.Program), ∀ (c n : Nat),
    (∃ u, LeanBF.Minsky.RunsTo M { pc := 0, c1 := 2 ^ Nat.pair c n, c2 := 0 } u) ↔
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n).Dom := by
  rcases minsky_computes partrec_evalPacked with ⟨M, hM⟩
  refine ⟨M, fun c n => ?_⟩
  have h := (hM (Nat.pair c n)).1
  simpa only [Nat.unpair_pair] using h

end Register

/-- A Brainfuck program for every `Nat.Partrec` function: from the tape
    encoding `2 ^ n` it halts exactly when `f n` is defined, and then holds
    `2 ^ x` in cell `2` for the value `x`, having written nothing. It never
    leaves cells `0` to `16`. -/
theorem brainfuck_computes_tape {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ (B : Program), Frame B 0 0 16 ∧ ∀ (n : Nat),
    (halts B (simState { pc := 0, c1 := 2 ^ n, c2 := 0 }) ↔
      (f n).Dom) ∧
    ∀ x ∈ f n,
      ∃ t, RunsTo (B, simState { pc := 0, c1 := 2 ^ n, c2 := 0 }) t ∧
        HaltsWith { pc := 0, c1 := 2 ^ x, c2 := 0 } t ∧ t.output = [] := by
  rcases Register.minsky_computes hf with ⟨M, hM⟩
  refine ⟨Compiler.compileProgram M, frame_compileProgram M, fun n =>
    ⟨(compiled_halts_iff M _).trans (hM n).1, fun x hx => ?_⟩⟩
  rcases (hM n).2 x hx with ⟨u, hu, hc1, hc2⟩
  rcases turingCompleteness_proof M _ u hu with ⟨t, ht, hptr, hflag, h1, h2⟩
  exact ⟨t, ht, ⟨hptr, hflag, h1.trans hc1, h2.trans hc2⟩,
    runsTo_output_of_writeFree _ t ht (writeFree_compileProgram M)⟩

/-- A single Brainfuck program whose halting decides every recursive
    code's halting.

    This is the whole argument, end to end. A code becomes a register machine
    by `machine_computes`, that machine becomes two counters by
    `compile_halts_iff`, the two counters become a Minsky machine by
    `runsTo_toMinsky_iff`, and the Minsky machine becomes Brainfuck by
    `compiled_halts_iff`. The program is fixed; only the starting tape
    varies, and it varies computably in the code and the input.

    A decider for Brainfuck halting would therefore decide
    `Nat.Partrec.Code` halting, which `ComputablePred.halting_problem`
    forbids. -/
theorem universal_brainfuck : ∃ (B : Program), ∀ (c n : Nat),
    halts B (simState { pc := 0, c1 := 2 ^ Nat.pair c n, c2 := 0 }) ↔
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n).Dom := by
  rcases brainfuck_computes_tape Register.partrec_evalPacked with ⟨B, _, hB⟩
  refine ⟨B, fun c n => ?_⟩
  have h := (hB (Nat.pair c n)).1
  simpa only [Nat.unpair_pair] using h

/-- The halting problem for recursive codes, restated over their code
    numbers. `ComputablePred.halting_problem` speaks of codes themselves,
    while a reduction that has to build a machine input speaks of numbers;
    the two are interchangeable, `Denumerable` making the transport
    computable. -/
theorem halting_problem_nat (n : Nat) :
    ¬ ComputablePred (fun c : Nat =>
      ((Denumerable.ofNat Nat.Partrec.Code c).eval n).Dom) := by
  intro h
  refine ComputablePred.halting_problem n ?_
  rcases h with ⟨inst, hcomp⟩
  refine ⟨fun c => (Denumerable.ofNat_encode c) ▸ inst (Encodable.encode c), ?_⟩
  have hc := hcomp.comp (Computable.encode (α := Nat.Partrec.Code))
  refine hc.of_eq (fun c => ?_)
  congr 1
  simp only [Denumerable.ofNat_encode]

/-- Brainfuck halting is undecidable.

    Stated as: no computable predicate decides, of a number `m`, whether the
    universal program halts on the tape `2 ^ m` encodes. That is the form the
    reduction actually delivers — the program is fixed, so what varies is the
    input, and a decision procedure for Brainfuck halting in any reasonable
    formulation would give one for this.

    The proof is the reduction read backwards. Deciding this predicate at
    `Nat.pair c n` decides whether code `c` halts on `n`, and pairing is
    computable, so `halting_problem_nat` is contradicted. -/
theorem brainfuck_halting_undecidable :
    ∃ B : Program, ¬ ComputablePred (fun m : Nat =>
      halts B (simState { pc := 0, c1 := 2 ^ m, c2 := 0 })) := by
  rcases universal_brainfuck with ⟨B, hB⟩
  refine ⟨B, fun h => ?_⟩
  -- Deciding the tape predicate at `pair c 0` decides code `c` on input `0`.
  refine halting_problem_nat 0 ?_
  rcases h with ⟨inst, hcomp⟩
  refine ⟨fun c => decidable_of_iff _ (hB c 0), ?_⟩
  have hpair : Computable (fun c : Nat => Nat.pair c 0) :=
    (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)).to_comp
  have hc := hcomp.comp hpair
  refine hc.of_eq (fun c => ?_)
  congr 1
  exact propext (hB c 0)

/-- `loadPower` stays within the cells the compiled program uses. -/
theorem frame_loadPower : Frame loadPower 0 0 16 :=
  ⟨0, 0, 4, by
    norm_num [loadPower, powerLoop, doubleLoop, returnLoop, disp],
    by omega, by omega, by omega⟩

/-- `printLog` stays within them too. -/
theorem frame_printLog : Frame printLog 0 4 16 :=
  ⟨4, 0, 4, by
    norm_num [printLog, logLoop, halveLoop, returnLoop, Compiler.clearHere, disp],
    by omega, by omega, by omega⟩

/-- `brainfuck_computes_tape` from a blank tape, reading `n` as input. -/
theorem brainfuck_computes_input {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ (B : Program), Frame B 0 0 16 ∧ ∀ (n : Nat),
    (halts B { State.mkEmpty with input := [n] } ↔
      (f n).Dom) ∧
    ∀ x ∈ f n,
      ∃ t, RunsTo (B, { State.mkEmpty with input := [n] }) t ∧
        HaltsWith { pc := 0, c1 := 2 ^ x, c2 := 0 } t ∧ t.output = [] := by
  rcases brainfuck_computes_tape hf with ⟨B, hframe, hB⟩
  refine ⟨loadPower ++ B, fapp frame_loadPower hframe, fun n =>
    ⟨(halts_loadPower_iff B _).trans (hB n).1, fun x hx => ?_⟩⟩
  rcases (hB n).2 x hx with ⟨t, ht, hfinal⟩
  exact ⟨t, RunsTo_append B _ t (runsTo_loadPower n) ht, hfinal⟩

/-- `universal_brainfuck` from a blank tape: the code and its argument arrive
    as one number on the input stream. -/
theorem universal_brainfuck_input : ∃ (B : Program), ∀ (c n : Nat),
    halts B { State.mkEmpty with input := [Nat.pair c n] } ↔
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n).Dom := by
  rcases brainfuck_computes_input Register.partrec_evalPacked with ⟨B, _, hB⟩
  refine ⟨B, fun c n => ?_⟩
  have h := (hB (Nat.pair c n)).1
  simpa only [Nat.unpair_pair] using h

/-- Brainfuck halting is undecidable from a blank tape: there is one program
    for which no computable predicate decides, of a number `m`, whether it
    halts when given `m` as its only input.

    `brainfuck_halting_undecidable` varies the starting tape. Here the tape is
    always blank and only the input stream varies. -/
theorem brainfuck_input_halting_undecidable :
    ∃ B : Program, ¬ ComputablePred (fun m : Nat =>
      halts B { State.mkEmpty with input := [m] }) := by
  rcases brainfuck_halting_undecidable with ⟨B, hB⟩
  exact ⟨loadPower ++ B, fun h => hB (h.of_eq fun m => halts_loadPower_iff B m)⟩

/-- Brainfuck computes every `Nat.Partrec` function with 17 cells. For each
    `f` there is a program that never leaves cells `0` to `16` and that, from
    a blank tape with `n` as its only input, halts exactly when `f n` is
    defined, and whose output is exactly `[x]` when, and only when, `f n` is
    `x`. -/
theorem brainfuck_computes_within {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ (B : Program), Frame B 0 4 16 ∧ ∀ (n : Nat),
    (halts B { State.mkEmpty with input := [n] } ↔
      (f n).Dom) ∧
    ∀ x, (∃ t, RunsTo (B, { State.mkEmpty with input := [n] }) t ∧
        t.output = [x]) ↔
      x ∈ f n := by
  rcases brainfuck_computes_input hf with ⟨B, hframe, hB⟩
  refine ⟨B ++ printLog, fapp hframe frame_printLog, fun n => ?_⟩
  -- A defined value `x` gives a run that writes exactly `x`.
  have hprint : ∀ x ∈ f n,
      ∃ t, RunsTo (B ++ printLog, { State.mkEmpty with input := [n] }) t ∧
        t.output = [x] := by
    intro x hx
    rcases (hB n).2 x hx with ⟨t, ht, ⟨hptr, _, h2, h3⟩, hout⟩
    exact ⟨_, RunsTo_append printLog t _ ht (runsTo_printLog t x hptr h2 h3),
      congrArg (x :: ·) hout⟩
  -- Any halting run passes through a halt of `B`, so `f n` is defined.
  have hdom : ∀ t, RunsTo (B ++ printLog, { State.mkEmpty with input := [n] }) t →
      (f n).Dom := by
    intro t ht
    rcases runsTo_append_factor _ t ht B printLog _ rfl with ⟨u, hu, _⟩
    exact (hB n).1.mp ((halts_iff_exists_runsTo B _).mpr ⟨u, hu⟩)
  refine ⟨(halts_iff_exists_runsTo _ _).trans ⟨fun ⟨t, ht⟩ => hdom t ht, fun hd => ?_⟩,
    fun x => ⟨fun ⟨t, ht, hout⟩ => ?_, hprint x⟩⟩
  · rcases Part.dom_iff_mem.mp hd with ⟨x, hx⟩
    rcases hprint x hx with ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  · -- The run is unique, so what it wrote is the value.
    rcases Part.dom_iff_mem.mp (hdom t ht) with ⟨y, hy⟩
    rcases hprint y hy with ⟨u, hu, huout⟩
    rw [runsTo_deterministic _ _ _ ht hu, huout] at hout
    rw [← List.singleton_inj.mp hout]
    exact hy

/-- Brainfuck computes every `Nat.Partrec` function. For each `f` there is
    a program that, from a blank tape with `n` as its only input, halts
    exactly when `f n` is defined, and whose output is exactly `[x]` when, and
    only when, `f n` is `x`. -/
theorem brainfuck_computes {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ (B : Program), ∀ (n : Nat),
    (halts B { State.mkEmpty with input := [n] } ↔
      (f n).Dom) ∧
    ∀ x, (∃ t, RunsTo (B, { State.mkEmpty with input := [n] }) t ∧
        t.output = [x]) ↔
      x ∈ f n :=
  (brainfuck_computes_within hf).imp fun _ h => h.2

/-- One Brainfuck program that runs every recursive code: `brainfuck_computes`
    for the function that runs a code on an argument. From a blank tape with
    `Nat.pair c n` as its only input it halts exactly when code `c` halts on
    `n`, and it writes `x`, and only `x`, exactly when `x` is what the code
    returns. -/
theorem universal_brainfuck_prints : ∃ (B : Program), ∀ (c n : Nat),
    (halts B { State.mkEmpty with input := [Nat.pair c n] } ↔
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n).Dom) ∧
    ∀ x, (∃ t, RunsTo (B, { State.mkEmpty with input := [Nat.pair c n] }) t ∧
        t.output = [x]) ↔
      x ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n := by
  rcases brainfuck_computes Register.partrec_evalPacked with ⟨B, hB⟩
  refine ⟨B, fun c n => ?_⟩
  have h := hB (Nat.pair c n)
  simpa only [Nat.unpair_pair] using h

end LeanBF
