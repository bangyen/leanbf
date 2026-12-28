/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.DecimalCompiler

/-!
# A Compiler That Needs Only Five Cells

`Core.Compiler` uses 17 cells, most of them scratch. This one compiles the same
two-counter machines into programs that use five, given cells that hold any
number:

```
  cell 0   one more than the program counter, or 0 to stop
  cell 1   scratch
  cell 2   counter 1
  cell 3   counter 2
  cell 4   one more than the next program counter
```

The saving is in how an instruction is found. `Small.dispatch` counts cell `0`
down through nested loops, one inside the other, and when it reaches zero the
instruction at that depth runs. Nothing has to be remembered on the way in or
out.

Every block starts and ends with the pointer on cell `0`.

## Main definitions

* `Small.decrement`: Subtract one from a counter, or jump if it is zero.
* `Small.execute`: What one instruction does.
* `Small.dispatch`: Run the instruction that cell `0` counts down to.
* `Small.pass`: One step of the machine.
* `Small.compile`: A two-counter machine as a Brainfuck program.
-/

namespace LeanBF

namespace Small

open Unary (incsAt decsAt whileCell)

/-- Go to `n` with cell `q` one lower, or to `z` if cell `q` is zero.
    Cell `1` holds the counter while the first loop is left. -/
def decrement (q : Int) (z n : Nat) : Program :=
  incsAt 4 (z + 1) ++
    (whileCell q (decsAt q 1 ++ (decsAt 4 (z + 1) ++ (incsAt 4 (n + 1) ++
      whileCell q (decsAt q 1 ++ incsAt 1 1)))) ++
        whileCell 1 (decsAt 1 1 ++ incsAt q 1))

/-- What one instruction does. A `halt` leaves cell `4` at zero. -/
def execute : Minsky.Instruction → Program
  | .inc1 next => incsAt 2 1 ++ incsAt 4 (next + 1)
  | .inc2 next => incsAt 3 1 ++ incsAt 4 (next + 1)
  | .jzdec1 z n => decrement 2 z n
  | .jzdec2 z n => decrement 3 z n
  | .halt => []

/-- Run the instruction that cell `0` counts down to, leaving cell `0` at zero.
    Past the last instruction, just clear the cell. -/
def dispatch : Minsky.Program → Program
  | [] => whileCell 0 (decsAt 0 1)
  | instr :: rest =>
    incsAt 1 1 ++ (whileCell 0 (decsAt 0 1 ++ (decsAt 1 1 ++ dispatch rest)) ++
      whileCell 1 (decsAt 1 1 ++ execute instr))

/-- One step of the machine. -/
def pass (m : Minsky.Program) : Program :=
  decsAt 0 1 ++ (dispatch m ++ whileCell 4 (decsAt 4 1 ++ incsAt 0 1))

/-- A two-counter machine as a Brainfuck program. -/
def compile (m : Minsky.Program) : Program := whileCell 0 (pass m)

end Small

end LeanBF
