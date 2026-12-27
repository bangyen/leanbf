/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Loader
import LeanBF.Theory.Packing
import LeanBF.Theory.Printer
import LeanBF.Theory.Simulate
import LeanBF.Theory.Universal
import LeanBF.Theory.WriteFree
import Mathlib.Computability.Halting

/-!
# A Universal Brainfuck Program

Joining the three reductions into one machine.

Each piece was proved on its own terms. `universal_machine` gives a register
machine whose halting is equivalent to a recursive code's;
`compile_halts_iff` compiles any register machine down to two counters; and
`runsTo_toMinsky_iff` reads a two-register program as a Minsky machine. This
module composes them.

The result is a single Minsky program whose halting on `(2 ^ Nat.pair c n, 0)`
is equivalent to code `c` halting on input `n`. Both the program and the
starting counters are concrete: the counters are a power of two, and the
program is fixed once and for all, only the input varying.

That is what a reduction needs. Mathlib's `ComputablePred.halting_problem`
says no computable predicate decides whether a code halts; a decision
procedure for this machine's halting would give one, since the map from `c`
and `n` to the starting counter is an ordinary computable function.

The compiled program expects its counter already on the tape, as a power of
two. Prefixing `loadPower` (`Theory.Loader`) reads the exponent from the input
and computes the power, so the same results hold from a blank tape with an
ordinary number as the only input.

Suffixing `printLog` (`Theory.Printer`) does the same for the result, which
the compiled program leaves on the tape as a power of two. The compiled
program itself contains no `.` (`Theory.WriteFree`), so what is printed is
the whole output: `universal_brainfuck_prints` is one Brainfuck program that
reads a code and its argument and writes what the code returns.

## Theorems

* `universal_minsky_value`: A Minsky machine that halts when a code does,
  holding its result as a power of two.
* `universal_minsky`: A Minsky machine whose halting decides any code's.
* `universal_brainfuck_value`: A Brainfuck program that halts when a code
  does, holding its result as a power of two.
* `universal_brainfuck`: A Brainfuck program whose halting decides any
  code's.
* `universal_brainfuck_prints`: One Brainfuck program that reads a code and
  its argument and writes the code's result.
* `halting_problem_nat`: The halting problem, over code numbers.
* `brainfuck_halting_undecidable`: Brainfuck halting is undecidable.
* `universal_brainfuck_input_value`: The universal program from a blank tape,
  with its result.
* `universal_brainfuck_input`: The universal program, from a blank tape.
* `brainfuck_input_halting_undecidable`: Halting is undecidable from a blank
  tape, with only the input varying.
-/

namespace LeanBF

namespace Register

/-- A single Minsky program that runs every recursive code: it halts exactly
    when the code does, and then holds `2 ^ x` for the code's result `x`, with
    the second counter empty. -/
theorem universal_minsky_value : ∃ (M : LeanBF.Minsky.Program), ∀ (c n : Nat),
    ((∃ u, LeanBF.Minsky.RunsTo M { pc := 0, c1 := 2 ^ Nat.pair c n, c2 := 0 } u) ↔
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n).Dom) ∧
    ∀ x ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n,
      ∃ u, LeanBF.Minsky.RunsTo M { pc := 0, c1 := 2 ^ Nat.pair c n, c2 := 0 } u ∧
        u.c1 = 2 ^ x ∧ u.c2 = 0 := by
  rcases universal_machine_value with ⟨U, hU⟩
  rcases exists_mentionsBelow U with ⟨R, hR⟩
  refine ⟨toMinsky (compile U), fun c n => ?_⟩
  -- The universal machine's start state is the packing layer's, written out.
  have hstate : ({ pc := 0, regs := fun i => if i = 0 then Nat.pair c n else 0 } : State)
      = loopState (Nat.pair c n) 0 := by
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
  · rw [minsky_halts_iff U (max R 1) hmax (by omega) (Nat.pair c n), hstate]
    exact (hU c n).1
  · intro x hx
    rcases (hU c n).2 x hx with ⟨v, hv, hregs⟩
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
  rcases universal_minsky_value with ⟨M, hM⟩
  exact ⟨M, fun c n => (hM c n).1⟩

end Register

/-- A single Brainfuck program that runs every recursive code: it halts
    exactly when the code does, and then holds `2 ^ x` in cell `2` for the
    code's result `x`, having written nothing. -/
theorem universal_brainfuck_value : ∃ (B : Program), ∀ (c n : Nat),
    (halts B (simState { pc := 0, c1 := 2 ^ Nat.pair c n, c2 := 0 }) ↔
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n).Dom) ∧
    ∀ x ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n,
      ∃ t, RunsTo (B, simState { pc := 0, c1 := 2 ^ Nat.pair c n, c2 := 0 }) t ∧
        HaltsWith { pc := 0, c1 := 2 ^ x, c2 := 0 } t ∧ t.output = [] := by
  rcases Register.universal_minsky_value with ⟨M, hM⟩
  refine ⟨Compiler.compileProgram M, fun c n =>
    ⟨(compiled_halts_iff M _).trans (hM c n).1, fun x hx => ?_⟩⟩
  rcases (hM c n).2 x hx with ⟨u, hu, hc1, hc2⟩
  rcases turingCompleteness_proof M _ u hu with ⟨t, ht, hptr, hflag, h1, h2⟩
  exact ⟨t, ht, ⟨hptr, hflag, h1.trans hc1, h2.trans hc2⟩,
    runsTo_output_of_writeFree _ t ht (writeFree_compileProgram M)⟩

/-- A single Brainfuck program whose halting decides every recursive
    code's halting.

    This is the whole argument, end to end. A code becomes a register machine
    by `universal_machine`, that machine becomes two counters by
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
  rcases universal_brainfuck_value with ⟨B, hB⟩
  exact ⟨B, fun c n => (hB c n).1⟩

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

/-- `universal_brainfuck_value` from a blank tape, reading the code and its
    argument as one number. -/
theorem universal_brainfuck_input_value : ∃ (B : Program), ∀ (c n : Nat),
    (halts B { State.mkEmpty with input := [Nat.pair c n] } ↔
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n).Dom) ∧
    ∀ x ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n,
      ∃ t, RunsTo (B, { State.mkEmpty with input := [Nat.pair c n] }) t ∧
        HaltsWith { pc := 0, c1 := 2 ^ x, c2 := 0 } t ∧ t.output = [] := by
  rcases universal_brainfuck_value with ⟨B, hB⟩
  refine ⟨loadPower ++ B, fun c n => ⟨(halts_loadPower_iff B _).trans (hB c n).1,
    fun x hx => ?_⟩⟩
  rcases (hB c n).2 x hx with ⟨t, ht, hfinal⟩
  exact ⟨t, RunsTo_append B _ t (runsTo_loadPower (Nat.pair c n)) ht, hfinal⟩

/-- `universal_brainfuck` from a blank tape: the code and its argument arrive
    as one number on the input stream. -/
theorem universal_brainfuck_input : ∃ (B : Program), ∀ (c n : Nat),
    halts B { State.mkEmpty with input := [Nat.pair c n] } ↔
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n).Dom := by
  rcases universal_brainfuck_input_value with ⟨B, hB⟩
  exact ⟨B, fun c n => (hB c n).1⟩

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

/-- One Brainfuck program that runs every recursive code. From a blank tape
    with `Nat.pair c n` as its only input it halts exactly when code `c`
    halts on `n`, and it writes `x`, and only `x`, exactly when `x` is what
    the code returns. -/
theorem universal_brainfuck_prints : ∃ (B : Program), ∀ (c n : Nat),
    (halts B { State.mkEmpty with input := [Nat.pair c n] } ↔
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n).Dom) ∧
    ∀ x, (∃ t, RunsTo (B, { State.mkEmpty with input := [Nat.pair c n] }) t ∧
        t.output = [x]) ↔
      x ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n := by
  rcases universal_brainfuck_input_value with ⟨B, hB⟩
  refine ⟨B ++ printLog, fun c n => ?_⟩
  -- A code that returns `x` gives a run that writes exactly `x`.
  have hprint : ∀ x ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n,
      ∃ t, RunsTo (B ++ printLog, { State.mkEmpty with input := [Nat.pair c n] }) t ∧
        t.output = [x] := by
    intro x hx
    rcases (hB c n).2 x hx with ⟨t, ht, ⟨hptr, _, h2, h3⟩, hout⟩
    exact ⟨_, RunsTo_append printLog t _ ht (runsTo_printLog t x hptr h2 h3),
      congrArg (x :: ·) hout⟩
  -- Any halting run passes through a halt of `B`, so the code halts too.
  have hdom : ∀ t, RunsTo (B ++ printLog, { State.mkEmpty with input := [Nat.pair c n] }) t →
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n).Dom := by
    intro t ht
    rcases runsTo_append_factor _ t ht B printLog _ rfl with ⟨u, hu, _⟩
    exact (hB c n).1.mp ((halts_iff_exists_runsTo B _).mpr ⟨u, hu⟩)
  refine ⟨(halts_iff_exists_runsTo _ _).trans ⟨fun ⟨t, ht⟩ => hdom t ht, fun hd => ?_⟩,
    fun x => ⟨fun ⟨t, ht, hout⟩ => ?_, hprint x⟩⟩
  · rcases Part.dom_iff_mem.mp hd with ⟨x, hx⟩
    rcases hprint x hx with ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  · -- The run is unique, so what it wrote is what the code returned.
    rcases Part.dom_iff_mem.mp (hdom t ht) with ⟨y, hy⟩
    rcases hprint y hy with ⟨u, hu, huout⟩
    rw [runsTo_deterministic _ _ _ ht hu, huout] at hout
    rw [← List.singleton_inj.mp hout]
    exact hy

end LeanBF
