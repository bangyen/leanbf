/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.FourCells
import LeanBF.Theory.Ring

/-!
# Four-Cell Compiler Tests

Packed machines run on a ring of just four cells.

## Main definitions

* `fourCells`: What a compiled machine writes on a ring of four cells.
-/

namespace LeanBF.Tests

open LeanBF RingState

/-- What a compiled machine writes on a ring of four cells, if it halts within
    `fuel` steps. Its registers use the primes `2` and `3`. -/
def fourCells (fuel : Nat) (p : Register.Program) (n : Nat) : Option (List Nat) :=
  let prog := Packed.program (fun r => if r = 0 then 2 else 3) 6 p
  let r := (advance .unbounded)^[fuel] (prog, blank 4 [n])
  if r.1 = [] then some r.2.output.reverse else none

/-- Stopping at once returns the input. -/
example : fourCells 300 [.halt] 1 = some [1] := by decide +kernel

/-- Adding one. -/
example : fourCells 700 [.inc 0 1] 1 = some [2] := by decide +kernel

/-- Clearing a register. -/
example : fourCells 500 [.jzdec 0 1 0] 1 = some [0] := by decide +kernel

example (p : Register.Program) (pr : Nat → Nat) (P : Nat) :
    Frame (Packed.program pr P p) 0 0 3 := Packed.frame_program pr P p

/-- Every partial recursive function has a program within four cells. -/
example {f : Nat →. Nat} (hf : Nat.Partrec f) : ∃ B : Program, Frame B 0 0 3 :=
  (Packed.packed_computes hf).imp fun _ h => h.1

end LeanBF.Tests
