/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.DecimalCompiler
import Mathlib.Computability.PostTuringMachine

/-!
# Compiling Turing Machines

The other compilers pack everything into numbers and take exponential time. This
one keeps the tape a tape: a square of the Turing machine is a block of seven
cells, and a step of the machine is a bounded number of steps of the program
(`turing_simulated`).

```
  cell 0   one more than the state, on the block with the head, else 0
  cell 1   the symbol
  cell 2   scratch
  cell 3   the new symbol
  cell 4   the new state
  cell 5   1 to move right
  cell 6   1 to move left
```

The machine is a Post-Turing machine from Mathlib, `Turing.TM0`, with symbols
`0` to `m` and states `0` to `k`. The symbol `0` is the blank, so a blank tape is
a blank tape.

## Main definitions

* `dispatch`: Run the case that a cell counts down to.
* `act`: Carry out one instruction, except for moving the head.
* `jump`: Move to another block if a cell says so.
* `settle`: Store the new symbol, move the head and store the new state.
* `body`: One step of the machine.
* `compile`: A Turing machine as a Brainfuck program.
* `load`: Read the input.
* `print`: Write the output.
* `run`: The machine with its input and output.
-/

namespace LeanBF

namespace Tm

open Turing Compiler Unary

/-- Run the case that cell `z` counts down to, using cell `2` for scratch. -/
def dispatch (z : Int) : List Program → Program
  | [] => []
  | first :: rest =>
    incsAt 2 1 ++ (whileCell z (atCell z [.dec_val] ++ (atCell 2 [.dec_val] ++ dispatch z rest)) ++
      whileCell 2 (atCell 2 [.dec_val] ++ first))

variable {m k : Nat}

/-- Carry out one instruction, except for moving the head. A new state goes to
    the block where the head will be. -/
def act (a : Fin (m + 1)) : Option (Fin (k + 1) × TM0.Stmt (Fin (m + 1))) → Program
  | none => incsAt 3 a
  | some (q, .write b) => incsAt 3 b ++ incsAt 4 (q + 1)
  | some (q, .move .right) => incsAt 3 a ++ (incsAt 5 1 ++ incsAt 11 (q + 1))
  | some (q, .move .left) => incsAt 3 a ++ (incsAt 6 1 ++ incsAt (-3) (q + 1))

/-- Move by `d` cells if cell `z` holds `1`, and clear it. -/
def jump (z d : Int) : Program :=
  movePtr 0 z ++ ([.loop (.dec_val :: movePtr 0 d)] ++ movePtr z 0)

/-- Store the new symbol, move the head and store the new state. -/
def settle : Program :=
  whileCell 3 (atCell 3 [.dec_val] ++ atCell 1 [.inc_val]) ++
    (jump 5 7 ++
      (jump 6 (-7) ++
        whileCell 4 (atCell 4 [.dec_val] ++ atCell 0 [.inc_val])))

/-- One step of the machine. -/
def body (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))) : Program :=
  atCell 0 [.dec_val] ++ (dispatch 0 (List.ofFn fun q =>
    dispatch 1 (List.ofFn fun a => act a (M q a))) ++ settle)

/-- A Turing machine as a Brainfuck program. It starts and ends on the block with
    the head. -/
def compile (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))) : Program := [.loop (body M)]

/-- Read the input onto the tape, up to a `0`, and put the head on its first
    symbol, in state `0`. -/
def load : Program :=
  movePtr 0 1 ++ ([.read] ++ ([.loop (movePtr 0 7 ++ [.read])] ++
    (movePtr 0 (-7) ++ ([.loop (movePtr 0 (-7))] ++ (movePtr 0 6 ++ [.inc_val])))))

/-- Write the symbols from the head on, up to a blank. -/
def print : Program := movePtr 0 1 ++ [.loop ([.write] ++ movePtr 0 7)]

/-- A Turing machine as a program that reads its input and writes its output. -/
def run (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))) : Program := load ++ (compile M ++ print)

end Tm

end LeanBF
