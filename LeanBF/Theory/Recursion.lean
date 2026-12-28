/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Rice

/-!
# The Recursion Theorem for Brainfuck

Whatever an algorithm does to programs, there is a program it leaves computing
the same function (`brainfuck_fixed_point`). So a program can be written as if
it had its own source to work with. For one, some program writes its own code
number and nothing else (`exists_quine`): `Encodable.encode` numbers the
programs, and the program can be read back from its number.

This is Kleene's recursion theorem, which Mathlib proves for codes. It carries
over because translation works both ways: `exists_computable_compiler` takes
codes to programs, and `exists_computable_decompiler` takes programs to codes.

## Theorems

* `exists_computable_decompiler`: Programs become codes by an algorithm.
* `brainfuck_fixed_point`: The recursion theorem for Brainfuck.
* `exists_quine`: Some program writes its own code number.
-/

namespace LeanBF

open Nat.Partrec (Code)

/-- An algorithm turns any program into a code for the function it computes. -/
theorem exists_computable_decompiler :
    ∃ decompiler : Program → Code, Computable decompiler ∧
      ∀ B, Code.eval (decompiler B) = progFun B := by
  -- One function runs every program, given the number of the program.
  have hprog : Computable fun m : Nat =>
      ((Encodable.decode (α := Program) m.unpair.1).getD [], [m.unpair.2]) :=
    ((Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.const [])).pair (Primrec.list_cons.comp (Primrec.snd.comp Primrec.unpair)
        (Primrec.const []))).to_comp
  have hrun : Partrec fun m : Nat =>
      progFun ((Encodable.decode (α := Program) m.unpair.1).getD []) m.unpair.2 :=
    (evalProg_partrec.comp (Computable.fst.comp hprog) (Computable.snd.comp hprog)).bind
      (singletonVal_primrec.to_comp.comp Computable.snd).ofOption
  rcases Code.exists_code.mp (Partrec.nat_iff.mp hrun) with ⟨u, hu⟩
  refine ⟨fun B => Code.curry u (Encodable.encode B),
    (Code.primrec₂_curry.comp (Primrec.const u) Primrec.encode).to_comp, fun B => ?_⟩
  funext n
  rw [Code.eval_curry, hu]
  change progFun ((Encodable.decode (α := Program) (Nat.pair _ n).unpair.1).getD [])
    (Nat.pair _ n).unpair.2 = _
  rw [Nat.unpair_pair, Encodable.encodek]
  rfl

/-- The recursion theorem for Brainfuck: whatever a computable function `F` on
    programs does, some program and its image compute the same function. -/
theorem brainfuck_fixed_point {F : Program → Program} (hF : Computable F) :
    ∃ B : Program, progFun (F B) = progFun B := by
  rcases exists_computable_compiler with ⟨compiler, hcomp, hcompiler⟩
  rcases exists_computable_decompiler with ⟨decompiler, hdecomp, hdecompiler⟩
  rcases Code.fixed_point (hdecomp.comp (hF.comp hcomp)) with ⟨c, hc⟩
  refine ⟨compiler c, ?_⟩
  rw [progFun_eq (hcompiler c), ← hc]
  exact (hdecompiler _).symm

/-- Some program writes its own code number, whatever its input. -/
theorem exists_quine : ∃ B : Program, ∀ n, progFun B n = Part.some (Encodable.encode B) := by
  rcases exists_computable_compiler with ⟨compiler, hcomp, hcompiler⟩
  rcases brainfuck_fixed_point (F := fun B => compiler (Code.const (Encodable.encode B)))
    (hcomp.comp (Code.primrec_const.comp Primrec.encode).to_comp) with ⟨B, hB⟩
  refine ⟨B, fun n => ?_⟩
  rw [← hB, progFun_eq (hcompiler _), Code.eval_const]

end LeanBF
