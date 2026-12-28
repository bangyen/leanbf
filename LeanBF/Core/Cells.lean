/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Instruction
import LeanBF.Core.State

/-!
# Cell Arithmetic

Brainfuck does not say what a cell holds. `Core.Semantics`, and every theorem
about computability, uses natural numbers of any size. Many programs in
circulation expect a byte instead, so that `+` takes `255` to `0` and `-`
takes `0` to `255`.

This module makes the arithmetic a parameter of the semantics. The rest of
the language is the same whatever a cell holds: moving, looping and output do
not look at how `+` works. `Theory.Cells` proves that `stepWith unbounded` is
`step`, so this is the same language and not a second one that resembles it.

## Main definitions

* `Cells`: What `+`, `-` and `,` do to a cell.
* `Cells.unbounded`: Natural numbers, with `-` leaving `0` at `0`.
* `Cells.byte`: Bytes, wrapping round at both ends.
* `Cells.bit`: Single bits, which `+` and `-` both flip.
* `stepWith`: A single step of the machine, for given cell arithmetic.
* `RunsToWith`: The reflexive-transitive closure of `stepWith`.
-/

namespace LeanBF

/-- What the commands that change a cell do to it. -/
structure Cells where
  /-- The effect of `+`. -/
  incr : Nat → Nat
  /-- The effect of `-`. -/
  decr : Nat → Nat
  /-- What `,` stores for a given input. -/
  store : Nat → Nat

/-- Cells that hold any natural number, where `-` leaves `0` at `0`. -/
def Cells.unbounded : Cells where
  incr n := n + 1
  decr n := n - 1
  store n := n

/-- Cells that hold a byte, where `+` takes `255` to `0` and `-` takes `0` to
    `255`. -/
def Cells.byte : Cells where
  incr n := (n + 1) % 256
  decr n := (n + 255) % 256
  store n := n % 256

/-- Cells that hold a single bit, which `+` and `-` both flip. -/
def Cells.bit : Cells where
  incr n := (n + 1) % 2
  decr n := (n + 1) % 2
  store n := n % 2

/-- A single step of the machine with the given cell arithmetic. Clause for
    clause this is `step`, with the arithmetic taken from `cells`. -/
def stepWith (cells : Cells) (prog : Program) (s : State) : Option (Program × State) :=
  match prog with
  | [] => none
  | .inc_ptr :: rest => some (rest, s.incPtr)
  | .dec_ptr :: rest => some (rest, s.decPtr)
  | .inc_val :: rest => some (rest, s.modifyCell cells.incr)
  | .dec_val :: rest => some (rest, s.modifyCell cells.decr)
  | .read :: rest =>
    some (rest, { s with
      tape := fun i => if i = s.ptr then cells.store (s.input.headD 0) else s.tape i
      input := s.input.tail })
  | .write :: rest => some (rest, { s with output := s.currentVal :: s.output })
  | .loop body :: rest =>
    if s.currentVal = 0 then some (rest, s) else some (body ++ [.loop body] ++ rest, s)

/-- Reflexive-transitive closure of `stepWith`, ending when the program is
    spent. -/
inductive RunsToWith (cells : Cells) : (Program × State) → State → Prop where
  | halt (s : State) : RunsToWith cells ([], s) s
  | step (p : Program) (s s' : State) (p' : Program) (s_final : State) :
      stepWith cells p s = some (p', s') → RunsToWith cells (p', s') s_final →
        RunsToWith cells (p, s) s_final

end LeanBF
