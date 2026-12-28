/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Cells

/-!
# Brainfuck on a Ring of Cells

The same language on a tape of fixed length, joined at the ends: moving right
from the last cell reaches the first, and moving left from the first reaches
the last. Nothing else changes, so every program still has a next step until
its instructions run out.

A real interpreter's tape is finite too. `Theory.Ring` proves that with cells
of bounded size, such as bytes, halting is then decidable.

## Main definitions

* `RingState`: A machine state on a ring of cells.
* `RingState.blank`: A ring of `0`s with the given input.
* `RingState.cell`: The current cell.
* `RingState.setCell`: Overwrite the current cell.
* `RingState.moveRight`: Move right, from the last cell to the first.
* `RingState.moveLeft`: Move left, from the first cell to the last.
* `RingState.stepWith`: A single step, for given cell arithmetic.
* `RingRunsTo`: The reflexive-transitive closure of that step.
-/

namespace LeanBF

/-- A machine state on a ring of cells. -/
structure RingState where
  /-- The position of the pointer in `tape`. -/
  ptr : Nat
  /-- All the cells. The length never changes. -/
  tape : List Nat
  /-- The remaining input stream. -/
  input : List Nat
  /-- The output stream produced so far, latest first. -/
  output : List Nat
  deriving DecidableEq, Inhabited

namespace RingState

/-- `size` cells holding `0`, with the pointer on the first. -/
def blank (size : Nat) (input : List Nat) : RingState where
  ptr := 0
  tape := List.replicate size 0
  input := input
  output := []

/-- The current cell. A ring with no cells at all reads as `0`. -/
def cell (s : RingState) : Nat := s.tape.getD s.ptr 0

/-- Overwrite the current cell. -/
def setCell (s : RingState) (v : Nat) : RingState := { s with tape := s.tape.set s.ptr v }

/-- Move the pointer right, from the last cell to the first. -/
def moveRight (s : RingState) : RingState :=
  { s with ptr := if s.ptr + 1 < s.tape.length then s.ptr + 1 else 0 }

/-- Move the pointer left, from the first cell to the last. -/
def moveLeft (s : RingState) : RingState :=
  { s with ptr := if s.ptr = 0 then s.tape.length - 1 else s.ptr - 1 }

/-- A single step of the machine with the given cell arithmetic, clause for
    clause the one in `Core.Cells`. -/
def stepWith (cells : Cells) (prog : Program) (s : RingState) : Option (Program × RingState) :=
  match prog with
  | [] => none
  | .inc_ptr :: rest => some (rest, s.moveRight)
  | .dec_ptr :: rest => some (rest, s.moveLeft)
  | .inc_val :: rest => some (rest, s.setCell (cells.incr s.cell))
  | .dec_val :: rest => some (rest, s.setCell (cells.decr s.cell))
  | .read :: rest =>
    some (rest, { s.setCell (cells.store (s.input.headD 0)) with input := s.input.tail })
  | .write :: rest => some (rest, { s with output := s.cell :: s.output })
  | .loop body :: rest =>
    if s.cell = 0 then some (rest, s) else some (body ++ [.loop body] ++ rest, s)

end RingState

/-- Reflexive-transitive closure of `RingState.stepWith`, ending when the
    program is spent. -/
inductive RingRunsTo (cells : Cells) : (Program × RingState) → RingState → Prop where
  | halt (s : RingState) : RingRunsTo cells ([], s) s
  | step (p : Program) (s s' : RingState) (p' : Program) (s_final : RingState) :
      RingState.stepWith cells p s = some (p', s') → RingRunsTo cells (p', s') s_final →
        RingRunsTo cells (p, s) s_final

end LeanBF
