/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.Interpreter

/-!
# Interpreter Tests

The numbering of programs on concrete cases, and the primitive recursion
results re-asserted.
-/

namespace LeanBF.Tests

open LeanBF

/-- A loop is its body's number plus `6`. -/
example : encodeInstr (.loop []) = 6 := by decide

example : encodeProg (parse "[-]") = Nat.succ (Nat.pair (Nat.succ (Nat.pair 3 0) + 6) 0) := by
  decide

/-- Nested loops survive the round trip. -/
example : decodeProg (encodeProg (parse "+[>[-]<.]")) = parse "+[>[-]<.]" :=
  decodeProg_encodeProg _

/-- Every number is a program's number, and no two programs share one. -/
example : Function.Bijective (Encodable.encode : Instruction → Nat) :=
  instrEquivNat.bijective

example (p q : Program) (h : encodeProg p = encodeProg q) : p = q := by
  rw [← decodeProg_encodeProg p, h, decodeProg_encodeProg]

/-- One primitive recursive function takes a step of any program. -/
example : Primrec₂ FinState.step := finStep_primrec isPrimrec_unbounded

/-- One primitive recursive function runs any program for any bound. -/
example : Primrec fun a : Nat × Program × FinState => FinState.runWithin a.1 a.2.1 a.2.2 :=
  runWithin_primrec

/-- Whether a program halts within a bound is therefore decidable by a
    primitive recursive test. -/
example : Primrec fun a : Nat × Program × List Nat =>
    (FinState.runWithin a.1 a.2.1 (FinState.ofInput a.2.2)).isSome :=
  Primrec.option_isSome.comp (runWithin_primrec.comp (Primrec.fst.pair
    ((Primrec.fst.comp Primrec.snd).pair
      (ofInput_primrec.comp (Primrec.snd.comp Primrec.snd)))))

end LeanBF.Tests
