/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Cells

/-!
# From Large Cells to Bits

`widen B` turns a program for cells that hold up to `B` into one for cells that
may hold only a bit. Every cell becomes a block of `B + 2` cells: a zero, as many
ones as the number in the cell, and zeros up to the end. Input and output are
written the same way, each number as ones with a zero after them.

A command becomes a bounded number of commands and scans within a block, so the
program slows down by at most a constant factor (`Theory.Widen`).

## Main definitions

* `capped`: Cells that hold up to `B`, where `+` does nothing at `B`.
* `scanRight`: Go right to a zero.
* `scanLeft`: Go left to a zero.
* `widenInc`: `+` on a block.
* `widenDec`: `-` on a block.
* `widenRead`: `,` on a block.
* `widenWrite`: `.` on a block.
* `widenOne`: The program for one command.
* `widen`: The program for all of them.
* `toBits`: Numbers as ones, with a zero after each.
-/

namespace LeanBF

/-- Cells that hold up to `B`. A `+` does nothing at `B`, and a `-` does nothing at
    `0`. -/
def capped (B : Nat) : Cells where
  incr n := min (n + 1) B
  decr n := n - 1
  store n := min n B

/-- Go right to a zero: `[>]`. -/
def scanRight : Instruction := .loop [.inc_ptr]

/-- Go left to a zero: `[<]`. -/
def scanLeft : Instruction := .loop [.dec_ptr]

/-- `>[>]+<[<]` adds a one. Then the last cell of the block is cleared, in case the
    block was full. -/
def widenInc (B : Nat) : Program :=
  .inc_ptr :: scanRight :: .inc_val :: .dec_ptr :: scanLeft ::
    (List.replicate (B + 1) .inc_ptr ++ .loop [.dec_val] :: List.replicate (B + 1) .dec_ptr)

/-- `>[>]<[-<[<]]` takes the last one away. -/
def widenDec : Program :=
  [.inc_ptr, scanRight, .dec_ptr, .loop [.dec_val, .dec_ptr, scanLeft]]

/-- `>[>]<[-<]>,[>,]<[<]` clears the block and reads ones up to a zero. -/
def widenRead : Program :=
  [.inc_ptr, scanRight, .dec_ptr, .loop [.dec_val, .dec_ptr], .inc_ptr, .read,
    .loop [.inc_ptr, .read], .dec_ptr, scanLeft]

/-- `>[.>].<[<]` writes the ones and a zero. -/
def widenWrite : Program :=
  [.inc_ptr, .loop [.write, .inc_ptr], .write, .dec_ptr, scanLeft]

mutual

/-- The program for one command. A loop looks at the first cell after the zero. -/
def widenOne (B : Nat) : Instruction → Program
  | .inc_ptr => List.replicate (B + 2) .inc_ptr
  | .dec_ptr => List.replicate (B + 2) .dec_ptr
  | .inc_val => widenInc B
  | .dec_val => widenDec
  | .read => widenRead
  | .write => widenWrite
  | .loop b => [.inc_ptr, .loop (.dec_ptr :: (widen B b ++ [.inc_ptr])), .dec_ptr]

/-- The program for all the commands of a program. -/
def widen (B : Nat) : Program → Program
  | [] => []
  | c :: p => widenOne B c ++ widen B p

end

/-- Numbers as ones, with a zero after each. -/
def toBits (l : List Nat) : List Nat := l.flatMap fun n => List.replicate n 1 ++ [0]

end LeanBF
