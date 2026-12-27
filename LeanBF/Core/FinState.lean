/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Cells

/-!
# The Finite Machine State

`State` holds its tape as a function on all of `Int`, which is convenient to
reason about but cannot be written down as data. A program that starts on a
blank tape only ever touches finitely many cells, so the same machine can run
on a finite tape: the current cell, and a list of cells on each side of it,
nearest first. Cells beyond the end of a list read as `0`.

A move or a write then touches only the front of a list. In `State` each
write wraps the tape in another function, so reading a cell gets slower as
the run goes on; here it does not.

`Theory.FinState` proves that the two machines agree.

## Main definitions

* `FinState`: A machine state with a finite tape.
* `FinState.ofInput`: The blank tape with a given input.
* `FinState.cellAt`: The cell a given distance from the pointer.
* `FinState.toState`: The `State` a finite state stands for.
* `FinState.setCell`: Replace the current cell.
* `FinState.moveRight`: Move the pointer right.
* `FinState.moveLeft`: Move the pointer left.
* `FinState.stepWith`: A single step of the machine, for given cell arithmetic.
* `FinState.step`: The same with unbounded cells.
* `FinState.runWithin`: The halting state, if reached within a step bound.
-/

namespace LeanBF

/-- A machine state whose tape is finite data. -/
structure FinState where
  /-- The pointer location on the tape. -/
  ptr : Int
  /-- The cells to the left of the pointer, nearest first. -/
  left : List Nat
  /-- The current cell. -/
  cell : Nat
  /-- The cells to the right of the pointer, nearest first. -/
  right : List Nat
  /-- The remaining input stream. -/
  input : List Nat
  /-- The output stream produced so far, latest first. -/
  output : List Nat
  deriving DecidableEq, Inhabited

namespace FinState

/-- The blank tape with the pointer at cell `0` and the given input. -/
def ofInput (input : List Nat) : FinState where
  ptr := 0
  left := []
  cell := 0
  right := []
  input := input
  output := []

/-- The cell at distance `d` from the pointer, or `0` past either end. -/
def cellAt (s : FinState) (d : Int) : Nat :=
  match d with
  | .ofNat 0 => s.cell
  | .ofNat (n + 1) => s.right.getD n 0
  | .negSucc n => s.left.getD n 0

/-- The state with an infinite tape that a finite state stands for. -/
def toState (s : FinState) : State where
  ptr := s.ptr
  tape := fun i => s.cellAt (i - s.ptr)
  input := s.input
  output := s.output

/-- Replace the current cell. -/
def setCell (s : FinState) (v : Nat) : FinState := { s with cell := v }

/-- Move the pointer right (`>`), extending the tape if it ends here. -/
def moveRight (s : FinState) : FinState :=
  { s with
    ptr := s.ptr + 1
    left := s.cell :: s.left
    cell := s.right.headD 0
    right := s.right.tail }

/-- Move the pointer left (`<`), extending the tape if it ends here. -/
def moveLeft (s : FinState) : FinState :=
  { s with
    ptr := s.ptr - 1
    left := s.left.tail
    cell := s.left.headD 0
    right := s.cell :: s.right }

/-- A single step of the machine with the given cell arithmetic, clause for
    clause the one in `Core.Cells`. -/
def stepWith (cells : Cells) (prog : Program) (s : FinState) : Option (Program × FinState) :=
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

/-- A single step with unbounded cells, which is the step of
    `Core.Semantics`. -/
def step (prog : Program) (s : FinState) : Option (Program × FinState) :=
  stepWith .unbounded prog s

/-- Run for at most `n` steps, returning the final state if the program has
    halted by then and `none` if it has not. -/
def runWithin (n : Nat) (prog : Program) (s : FinState) : Option FinState :=
  match n, prog with
  | _, [] => some s
  | 0, _ :: _ => none
  | n + 1, instr :: rest =>
    match step (instr :: rest) s with
    | none => some s
    | some (prog', s') => runWithin n prog' s'

end FinState

end LeanBF
