/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.DecimalCompiler
import LeanBF.Core.Register

/-!
# A Compiler That Needs Only Three Cells

This one compiles register machines, with any number of registers, into programs
that use three cells, given cells that hold any number:

```
  cell 0   the whole state of the machine, as one number
  cell 1   the next state
  cell 2   one more than a quotient, or 0 to stop
```

The registers are packed as powers of primes into one number `g`, and the state
is `L * g + pc`, where `L` is more than any program counter. Then the remainder
modulo `L * P`, for `P` the product of the primes, says which instruction is
next and which registers are empty. In each case the new state is a fixed
multiple of the quotient plus a constant, as in Conway's generalized Collatz
functions.

The way to do that in three cells is Ørjan Johansen's
(<https://esolangs.org/wiki/Collatz_function>). With no cell to spare for
remembering which case applies, `Packed.dispatch` supposes at every depth that
this is the one, and works out the next state from the quotient. If cell `0` is
not empty after all, it divides to get the quotient back and goes one deeper.

Every block starts and ends with the pointer on cell `0`.

## Main definitions

* `Packed.dispatch`: Divide once, or run the case for the remainder.
* `Packed.pass`: One pass of the main loop.
* `Packed.action`: What one instruction does to one remainder.
* `Packed.cases`: The case for every remainder.
* `Packed.compile`: A register machine as a Brainfuck program.
* `Packed.load`: Read `n` and set up the start state.
* `Packed.print`: Write `x`, given `2 ^ x` in cell `0`.
* `Packed.program`: All three together.
-/

namespace LeanBF

namespace Packed

open Unary (atCell incsAt decsAt whileCell)

/-- Run the case that cell `0` counts down to. A case `(a, b, c)` takes the
    quotient `q` in cell `2` to `a * q + b` in cell `1` and `c` in cell `2`.
    Past the last one, count the division and move the rest to cell `1`. -/
def dispatch : List (Nat × Nat × Nat) → Program
  | [] => incsAt 2 2 ++ whileCell 0 (decsAt 0 1 ++ incsAt 1 1)
  | (a, b, c) :: rest =>
    whileCell 2 (decsAt 2 1 ++ incsAt 1 a) ++ (incsAt 2 c ++ (incsAt 1 b ++
      whileCell 0 (decsAt 0 1 ++ (decsAt 1 b ++ (whileCell 1 (decsAt 1 a ++ incsAt 2 1) ++
        (decsAt 2 c ++ dispatch rest))))))

/-- One pass of the main loop. -/
def pass (table : List (Nat × Nat × Nat)) : Program :=
  decsAt 2 1 ++ (dispatch table ++ whileCell 1 (decsAt 1 1 ++ incsAt 0 1))

/-- What an instruction does when the packed registers leave `h` modulo `P`.
    `pr` gives each register its prime, and `k` is the length of the program. -/
def action (pr : Nat → Nat) (P k h : Nat) : Option Register.Instruction → Nat × Nat × Nat
  | some (.inc r next) => ((k + 1) * (pr r * P), (k + 1) * (pr r * h) + min next k, 1)
  | some (.jzdec r z n) =>
    if h % pr r = 0 then ((k + 1) * (P / pr r), (k + 1) * (h / pr r) + min n k, 1)
    else ((k + 1) * P, (k + 1) * h + min z k, 1)
  | some .halt | none => (P, h, 0)

/-- The case for every remainder. -/
def cases (pr : Nat → Nat) (P : Nat) (p : Register.Program) : List (Nat × Nat × Nat) :=
  (List.range ((p.length + 1) * P)).map fun v =>
    action pr P p.length (v / (p.length + 1))
      (p : List Register.Instruction)[v % (p.length + 1)]?

/-- A register machine as a Brainfuck program. `P` is the product of the
    registers' primes. -/
def compile (pr : Nat → Nat) (P : Nat) (p : Register.Program) : Program :=
  whileCell 2 (pass (cases pr P p))

/-- Read `n`, leave `L * 2 ^ n` in cell `0`, and set cell `2`. -/
def load (L : Nat) : Program :=
  atCell 2 [.read] ++ (incsAt 0 1 ++
    (whileCell 2 (decsAt 2 1 ++ (whileCell 0 (decsAt 0 1 ++ incsAt 1 2) ++
      whileCell 1 (decsAt 1 1 ++ incsAt 0 1))) ++
        (whileCell 0 (decsAt 0 1 ++ incsAt 1 L) ++
          (whileCell 1 (decsAt 1 1 ++ incsAt 0 1) ++ incsAt 2 1))))

/-- With `2 ^ x` in cell `0`, write `x`. -/
def print : Program :=
  decsAt 0 1 ++ (whileCell 0 (decsAt 0 1 ++ (whileCell 0 (decsAt 0 2 ++ incsAt 1 1) ++
    (whileCell 1 (decsAt 1 1 ++ incsAt 0 1) ++ incsAt 2 1))) ++ atCell 2 [.write])

/-- Read `n`, run the machine with `n` in its first register, and write what
    that register holds at the end. -/
def program (pr : Nat → Nat) (P : Nat) (p : Register.Program) : Program :=
  load (p.length + 1) ++ (compile pr P p ++ print)

end Packed

end LeanBF
