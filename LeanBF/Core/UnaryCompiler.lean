/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Cells
import LeanBF.Core.Compiler

/-!
# A Compiler That Needs Only Bits

`Core.Compiler` keeps each counter, and the program counter, as the value of
one cell, so it needs cells of any size. This one keeps every cell at `0` or
`1`, so its programs behave the same whether a cell is a bit, a byte or a
natural number.

A counter is in unary: a row of that many `1`s, running outwards from the
control cells, with one counter on each side. Adding one writes a `1` at the
far end, subtracting one erases the last, and the nearest cell says whether
the counter is zero. The program counter is a flag per instruction, with a
second set of flags for the next instruction, so that one pass over the main
loop takes exactly one step.

```
  ... 1 1 1 | 0 | run | flags | next | x y e | 0 | 1 1 1 1 ...
  counter 2   0    1                           base   counter 1
```

Every block starts and ends with the pointer on cell `0`, so what a block does
is a function of the tape alone.

## Main definitions

* `Cells.HoldsBit`: The cells can hold `0` and `1`.
* `Unary.atCell`: Go to a cell, do something there, and return.
* `Unary.whileCell`: Repeat a block while a cell is not zero.
* `Unary.base`: The cell before the right-hand counter.
* `Unary.incRight`: Add one to the right-hand counter.
* `Unary.incLeft`: Add one to the left-hand counter.
* `Unary.decRight`: Subtract one from the right-hand counter.
* `Unary.decLeft`: Subtract one from the left-hand counter.
* `Unary.branch`: Do one of two blocks, by whether a cell is zero.
* `Unary.jump`: Choose the next instruction, or stop.
* `Unary.instrBlock`: What one instruction does.
* `Unary.dispatch`: Run whichever instruction is flagged.
* `Unary.advanceFlags`: Make the next instruction the current one.
* `Unary.start`: Flag the first instruction.
* `Unary.compile`: A two-counter machine as a Brainfuck program.
* `Unary.moveBack`: Add the left-hand counter to the right-hand one.
* `Unary.load`: Read `n` and set the right-hand counter to `2 ^ n`.
* `Unary.print`: Write `x`, given `2 ^ x` in the right-hand counter.
* `Unary.program`: The whole program, from input to output.
-/

namespace LeanBF

/-- The cells can hold `0` and `1`: adding one to `0`, taking one from `1`,
    and storing either, do what they should. Nothing is asked of any other
    value. -/
structure Cells.HoldsBit (cells : Cells) : Prop where
  /-- `+` takes `0` to `1`. -/
  incr_zero : cells.incr 0 = 1
  /-- `-` takes `1` to `0`. -/
  decr_one : cells.decr 1 = 0
  /-- Storing `0` stores `0`. -/
  store_zero : cells.store 0 = 0
  /-- Storing `1` stores `1`. -/
  store_one : cells.store 1 = 1

namespace Unary

open Compiler (movePtr)

/-- Go from cell `0` to cell `q`, run `p` there, and return. -/
def atCell (q : Int) (p : Program) : Program := movePtr 0 q ++ p ++ movePtr q 0

/-- Repeat `body`, which starts and ends on cell `0`, while cell `q` is not
    zero. -/
def whileCell (q : Int) (body : Program) : Program :=
  atCell q [.loop (movePtr q 0 ++ body ++ movePtr 0 q)]

/-- The cell before the right-hand counter, in a layout for `k` instructions. -/
def base (k : Nat) : Int := 5 + 2 * k

/-- Add one to the counter to the right of cell `b`. -/
def incRight (b : Int) : Program :=
  atCell b [.inc_ptr, .loop [.inc_ptr], .inc_val, .loop [.dec_ptr]]

/-- Add one to the counter to the left of cell `0`. -/
def incLeft : Program := [.dec_ptr, .loop [.dec_ptr], .inc_val, .loop [.inc_ptr]]

/-- Subtract one from the counter to the right of cell `b`, which must not be
    zero. -/
def decRight (b : Int) : Program :=
  atCell b [.inc_ptr, .loop [.inc_ptr], .dec_ptr, .dec_val, .dec_ptr, .loop [.dec_ptr]]

/-- Subtract one from the counter to the left of cell `0`, which must not be
    zero. -/
def decLeft : Program :=
  [.dec_ptr, .loop [.dec_ptr], .inc_ptr, .dec_val, .inc_ptr, .loop [.inc_ptr]]

/-- Run `nonzero` if cell `h` is `1` and `zero` if it is `0`, using the cells
    `x`, `y` and `e`, which start and end at `0`. The test copies `h` and puts
    it back, so either block finds the tape as it was. -/
def branch (h x y e : Int) (zero nonzero : Program) : Program :=
  atCell e [.inc_val] ++
  whileCell h (atCell h [.dec_val] ++ (atCell x [.inc_val] ++ atCell y [.inc_val])) ++
  whileCell y (atCell y [.dec_val] ++ atCell h [.inc_val]) ++
  whileCell x (atCell x [.dec_val] ++ (atCell e [.dec_val] ++ nonzero)) ++
  whileCell e (atCell e [.dec_val] ++ zero)

/-- Flag `n` as the next instruction, or stop if there is no such one. -/
def jump (k n : Nat) : Program :=
  if n < k then atCell (2 + k + n) [.inc_val] else atCell 1 [.dec_val]

/-- What one instruction does, once its own flag is cleared. -/
def instrBlock (k : Nat) : Minsky.Instruction → Program
  | .inc1 n => incRight (base k) ++ jump k n
  | .inc2 n => incLeft ++ jump k n
  | .jzdec1 z n =>
    branch (base k + 1) (2 + 2 * k) (3 + 2 * k) (4 + 2 * k) (jump k z)
      (decRight (base k) ++ jump k n)
  | .jzdec2 z n =>
    branch (-1) (2 + 2 * k) (3 + 2 * k) (4 + 2 * k) (jump k z) (decLeft ++ jump k n)
  | .halt => atCell 1 [.dec_val]

/-- Run whichever instruction is flagged, of those numbered from `i`. -/
def dispatch (k : Nat) : Nat → Minsky.Program → Program
  | _, [] => []
  | i, instr :: rest =>
    whileCell (2 + i) (atCell (2 + i) [.dec_val] ++ instrBlock k instr) ++ dispatch k (i + 1) rest

/-- Move the flag for the next instruction, among the first `n`, to the flags
    for the current one. -/
def advanceFlags (k : Nat) : Nat → Program
  | 0 => []
  | n + 1 =>
    advanceFlags k n ++
      whileCell (2 + k + n) (atCell (2 + k + n) [.dec_val] ++ atCell (2 + n) [.inc_val])

/-- Set the machine running at its first instruction, if it has one. -/
def start (m : Minsky.Program) : Program :=
  if m = [] then [] else atCell 1 [.inc_val] ++ atCell 2 [.inc_val]

/-- A two-counter machine as a Brainfuck program, from its counters in unary
    to its counters in unary. -/
def compile (m : Minsky.Program) : Program :=
  start m ++ whileCell 1 (dispatch m.length 0 m ++ advanceFlags m.length m.length)

/-- Add the left-hand counter to the right-hand one, leaving it at zero. -/
def moveBack (b : Int) : Program := whileCell (-1) (decLeft ++ incRight b)

/-- Read `1`s until the input ends or gives a `0`, setting the right-hand
    counter to `2 ^ n` for `n` of them. Cell `x` holds what was read. -/
def load (b x : Int) : Program :=
  incRight b ++ atCell x [.read] ++
  whileCell x (atCell x [.dec_val] ++
    (whileCell (b + 1) (decRight b ++ (incLeft ++ incLeft)) ++ (moveBack b ++ atCell x [.read])))

/-- With `2 ^ x` in the right-hand counter, write `x` `1`s by halving it down
    to `1`. -/
def print (b : Int) : Program :=
  whileCell (b + 2) (atCell (b + 2) [.write] ++
    (whileCell (b + 1) (decRight b ++ (decRight b ++ incLeft)) ++ moveBack b))

/-- The whole program: read `n` in unary, run the machine on `2 ^ n`, and
    write `x` in unary when it leaves `2 ^ x`. -/
def program (m : Minsky.Program) : Program :=
  load (base m.length) (2 + 2 * m.length) ++ (compile m ++ print (base m.length))

end Unary

end LeanBF
