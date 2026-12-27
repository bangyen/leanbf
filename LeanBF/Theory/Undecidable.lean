/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.Packing
import LeanBF.Theory.Simulate
import LeanBF.Theory.Universal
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

The compiled program expects its counter already on the tape. Prefixing
`loadCounter`, the six commands `+>>,<<`, reads it from the input instead, so
the same results hold from a blank tape with only the input varying.

## Main definitions

* `loadCounter`: The loader `+>>,<<`, reading the first counter from input.

## Theorems

* `universal_minsky`: A Minsky machine whose halting decides any code's.
* `universal_brainfuck`: A Brainfuck program whose halting decides any
  code's.
* `halting_problem_nat`: The halting problem, over code numbers.
* `brainfuck_halting_undecidable`: Brainfuck halting is undecidable.
* `parse_loadCounter`: `loadCounter` is what `+>>,<<` parses to.
* `stepsToHalt_loadCounter`: The loader takes six steps to reach the
  simulating state.
* `halts_loadCounter_iff`: Loading the counter from input preserves halting.
* `universal_brainfuck_input`: The universal program, from a blank tape.
* `brainfuck_input_halting_undecidable`: Halting is undecidable from a blank
  tape, with only the input varying.
-/

namespace LeanBF

namespace Register

/-- A single Minsky program whose halting decides every recursive
    code's halting.

    The program is fixed; only the starting counter varies, and it varies as
    `2 ^ Nat.pair c n` — a computable function of the code and the input,
    which is what makes this a reduction rather than merely an
    equivalence. -/
theorem universal_minsky : ∃ (M : LeanBF.Minsky.Program), ∀ (c n : Nat),
    (∃ u, LeanBF.Minsky.RunsTo M { pc := 0, c1 := 2 ^ Nat.pair c n, c2 := 0 } u) ↔
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n).Dom := by
  rcases universal_machine with ⟨U, hU⟩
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
  rw [minsky_halts_iff U (max R 1) (fun i hi => by
    have := hR i hi
    cases hc : U[i] with
    | inc r next => rw [hc] at this; simp only [instrMentionsBelow] at this ⊢; omega
    | jzdec r z nz => rw [hc] at this; simp only [instrMentionsBelow] at this ⊢; omega
    | halt => simp only [instrMentionsBelow]) (by omega) (Nat.pair c n), hstate]
  exact hU c n

end Register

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
  rcases Register.universal_minsky with ⟨M, hM⟩
  exact ⟨Compiler.compileProgram M, fun c n => (compiled_halts_iff M _).trans (hM c n)⟩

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

/-- The loader `+>>,<<`: from a blank tape, set the running flag and read the
    first counter from the input, returning to cell `0`. -/
def loadCounter : Program :=
  [.inc_val, .inc_ptr, .inc_ptr, .read, .dec_ptr, .dec_ptr]

/-- `loadCounter` is what the source `+>>,<<` parses to. -/
theorem parse_loadCounter : parse "+>>,<<" = loadCounter := by
  rfl

/-- Running `loadCounter` on a blank tape with input `k` takes six steps and
    leaves exactly the simulating state with first counter `k`. -/
theorem stepsToHalt_loadCounter (B : Program) (k n : Nat) :
    stepsToHalt (n + 6) (loadCounter ++ B) { State.mkEmpty with input := [k] } =
      stepsToHalt n B (simState { pc := 0, c1 := k, c2 := 0 }) + 6 := by
  have hstate : (⟨0, fun i => if i = 2 then k else if i = 0 then 1 else 0, [], []⟩ : State) =
      simState { pc := 0, c1 := k, c2 := 0 } := by
    refine State.ext rfl (funext fun i => ?_) rfl rfl
    simp only [simState]
    split_ifs <;> first | rfl | omega
  rw [← hstate]
  rfl

/-- A program started by `loadCounter` on a blank tape halts exactly when it
    halts from the simulating state holding that input. -/
theorem halts_loadCounter_iff (B : Program) (k : Nat) :
    halts (loadCounter ++ B) { State.mkEmpty with input := [k] } ↔
      halts B (simState { pc := 0, c1 := k, c2 := 0 }) := by
  constructor
  · rintro ⟨n, hn⟩
    -- The loader alone takes six steps, so no smaller bound can hold.
    match n, hn with
    | 0, hn | 1, hn | 2, hn | 3, hn | 4, hn | 5, hn => exact absurd hn (Nat.lt_irrefl _)
    | m + 6, hn =>
      unfold haltsWithin at hn
      rw [stepsToHalt_loadCounter] at hn
      exact ⟨m, Nat.lt_of_add_lt_add_right hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨n + 6, ?_⟩
    unfold haltsWithin
    rw [stepsToHalt_loadCounter]
    exact Nat.add_lt_add_right hn 6

/-- `universal_brainfuck` from a blank tape: the code and its argument arrive
    as one number on the input stream. -/
theorem universal_brainfuck_input : ∃ (B : Program), ∀ (c n : Nat),
    halts B { State.mkEmpty with input := [2 ^ Nat.pair c n] } ↔
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n).Dom := by
  rcases universal_brainfuck with ⟨B, hB⟩
  exact ⟨loadCounter ++ B, fun c n => (halts_loadCounter_iff B _).trans (hB c n)⟩

/-- Brainfuck halting is undecidable from a blank tape: there is one program
    for which no computable predicate decides, of a number `m`, whether it
    halts when given `2 ^ m` as its only input.

    `brainfuck_halting_undecidable` varies the starting tape. Here the tape is
    always blank and only the input stream varies. -/
theorem brainfuck_input_halting_undecidable :
    ∃ B : Program, ¬ ComputablePred (fun m : Nat =>
      halts B { State.mkEmpty with input := [2 ^ m] }) := by
  rcases brainfuck_halting_undecidable with ⟨B, hB⟩
  exact ⟨loadCounter ++ B, fun h => hB (h.of_eq fun m => halts_loadCounter_iff B (2 ^ m))⟩

end LeanBF
