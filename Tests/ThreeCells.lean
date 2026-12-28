/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Ring
import LeanBF.Theory.ThreeCells

/-!
# Three-Cell Compiler Tests

Packed machines run on a ring of just three cells.

## Main definitions

* `threeCells`: What a compiled machine writes on a ring of three cells.
-/

namespace LeanBF.Tests

open LeanBF RingState

/-- What a compiled machine writes on a ring of three cells, if it halts within
    `fuel` steps. Its registers use the primes `2` and `3`. -/
def threeCells (fuel : Nat) (p : Register.Program) (n : Nat) : Option (List Nat) :=
  let prog := Packed.program (fun r => if r = 0 then 2 else 3) 6 p
  let r := (advance .unbounded)^[fuel] (prog, blank 3 [n])
  if r.1 = [] then some r.2.output.reverse else none

/-- Stopping at once returns the input. -/
example : threeCells 600 [.halt] 1 = some [1] := by decide +kernel

/-- Adding one. -/
example : threeCells 1500 [.inc 0 1] 1 = some [2] := by decide +kernel

/-- Clearing a register. -/
example : threeCells 1000 [.jzdec 0 1 0] 1 = some [0] := by decide +kernel

example (p : Register.Program) (pr : Nat → Nat) (P : Nat) :
    Frame (Packed.program pr P p) 0 0 2 := Packed.frame_program pr P p

/-- Every partial recursive function has a program within three cells. -/
example {f : Nat →. Nat} (hf : Nat.Partrec f) : ∃ B : Program, Frame B 0 0 2 :=
  (Packed.packed_computes hf).imp fun _ h => h.1

end LeanBF.Tests
