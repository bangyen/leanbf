/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.DecimalCompiler
import LeanBF.Core.Register

/-!
# A Compiler That Needs Only Four Cells

This one compiles register machines, with any number of registers, into programs
that use four cells, given cells that hold any number:

```
  cell 0   the whole state of the machine, as one number, or 0 to stop
  cell 1   scratch
  cell 2   a quotient
  cell 3   the next state
```

The registers are packed as powers of primes into one number `g`, and the state
is `L * g + pc + 1`, where `L` is more than any program counter. Then the
remainder modulo `L * P`, for `P` the product of the primes, says which
instruction is next and which registers are empty. In each case the new state is
a fixed multiple of the quotient plus a constant, as in Conway's generalized
Collatz functions.

Every block starts and ends with the pointer on cell `0`.

## Main definitions

* `Packed.scale`: Move a multiple of the quotient, plus a constant, to cell `3`.
* `Packed.finish`: Leave the packed registers in cell `2` and stop.
* `Packed.dispatch`: Divide once, or run the case for the remainder.
* `Packed.pass`: One pass of the main loop.
* `Packed.action`: What one instruction does to one remainder.
* `Packed.cases`: The program for every remainder.
* `Packed.compile`: A register machine as a Brainfuck program.
* `Packed.load`: Read `n` and set up the start state.
* `Packed.print`: Write `x`, given `2 ^ x` in cell `2`.
* `Packed.program`: All three together.
-/

namespace LeanBF

namespace Packed

open Unary (atCell incsAt decsAt whileCell)

/-- Add `a` times cell `2`, and `b`, to cell `3`, clearing cell `2`. -/
def scale (a b : Nat) : Program :=
  whileCell 2 (decsAt 2 1 ++ incsAt 3 a) ++ incsAt 3 b

/-- Leave `a` times cell `2`, plus `b`, in cell `2`. Cell `3` ends at zero,
    which stops the machine. -/
def finish (a b : Nat) : Program :=
  scale a b ++ whileCell 3 (decsAt 3 1 ++ incsAt 2 1)

/-- Run the case that cell `0` counts down to. Past the last one, add one to the
    quotient in cell `2` and move the rest of cell `0` to cell `3`. -/
def dispatch : List Program → Program
  | [] => incsAt 3 1 ++ (whileCell 0 (decsAt 0 1 ++ incsAt 3 1) ++ incsAt 2 1)
  | first :: rest =>
    incsAt 1 1 ++ (whileCell 0 (decsAt 0 1 ++ (decsAt 1 1 ++ dispatch rest)) ++
      whileCell 1 (decsAt 1 1 ++ first))

/-- One pass of the main loop. -/
def pass (table : List Program) : Program :=
  decsAt 0 1 ++ (dispatch table ++ whileCell 3 (decsAt 3 1 ++ incsAt 0 1))

/-- What an instruction does when the packed registers leave `h` modulo `P`.
    `pr` gives each register its prime, and `k` is the length of the program. -/
def action (pr : Nat → Nat) (P k h : Nat) : Option Register.Instruction → Program
  | some (.inc r next) =>
    scale ((k + 1) * (pr r * P)) ((k + 1) * (pr r * h) + min next k + 1)
  | some (.jzdec r z n) =>
    if h % pr r = 0 then scale ((k + 1) * (P / pr r)) ((k + 1) * (h / pr r) + min n k + 1)
    else scale ((k + 1) * P) ((k + 1) * h + min z k + 1)
  | some .halt | none => finish P h

/-- The program for every remainder. -/
def cases (pr : Nat → Nat) (P : Nat) (p : Register.Program) : List Program :=
  (List.range ((p.length + 1) * P)).map fun v =>
    action pr P p.length (v / (p.length + 1))
      (p : List Register.Instruction)[v % (p.length + 1)]?

/-- A register machine as a Brainfuck program. `P` is the product of the
    registers' primes. -/
def compile (pr : Nat → Nat) (P : Nat) (p : Register.Program) : Program :=
  whileCell 0 (pass (cases pr P p))

/-- Read `n` and leave `L * 2 ^ n + 1` in cell `0`. -/
def load (L : Nat) : Program :=
  atCell 3 [.read] ++ (incsAt 2 1 ++
    (whileCell 3 (decsAt 3 1 ++ (whileCell 2 (decsAt 2 1 ++ incsAt 1 2) ++
      whileCell 1 (decsAt 1 1 ++ incsAt 2 1))) ++
        (incsAt 0 1 ++ whileCell 2 (decsAt 2 1 ++ incsAt 0 L))))

/-- With `2 ^ x` in cell `2`, write `x`. -/
def print : Program :=
  decsAt 2 1 ++ (whileCell 2 (decsAt 2 1 ++ (whileCell 2 (decsAt 2 2 ++ incsAt 1 1) ++
    (whileCell 1 (decsAt 1 1 ++ incsAt 2 1) ++ incsAt 0 1))) ++ atCell 0 [.write])

/-- Read `n`, run the machine with `n` in its first register, and write what
    that register holds at the end. -/
def program (pr : Nat → Nat) (P : Nat) (p : Register.Program) : Program :=
  load (p.length + 1) ++ (compile pr P p ++ print)

end Packed

end LeanBF
