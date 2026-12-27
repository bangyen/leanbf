/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.FinState

/-!
# Running Programs for Real

The run loop behind the `leanbf` command. A real program may run for a long
time or for ever, so it is run in rounds: a fixed number of steps, after
which whatever was written is handed over and the output emptied. That lets
output appear as it is produced, and keeps it from piling up in memory.

The command itself only repeats `runRound` until the program is spent and
writes the numbers it returns. It works for any cell arithmetic, and
`Theory.Runner` proves that it gives the output of the program's run, so what is left to trust is the reading and writing of
bytes, and Lean's compiler.

Nothing here imports Mathlib, which keeps the executable small.

## Main definitions

* `runSteps`: Run for a number of steps, returning what is left to do.
* `runRound`: Run for a number of steps and hand over the output.
* `runRounds`: Several rounds, with their output joined.
-/

namespace LeanBF

/-- Run for `n` steps, or until the program halts. Unlike
    `FinState.runWithin` this returns the configuration either way, so a run
    can be resumed. -/
def runSteps (cells : Cells) : Nat → Program → FinState → Program × FinState
  | 0, prog, s => (prog, s)
  | _ + 1, [], s => ([], s)
  | n + 1, instr :: rest, s =>
    match FinState.stepWith cells (instr :: rest) s with
    | none => (instr :: rest, s)
    | some (prog', s') => runSteps cells n prog' s'

/-- Run for `size` steps, returning the output written, earliest first, and
    the configuration to go on from, with its output emptied. -/
def runRound (cells : Cells) (size : Nat) (prog : Program) (s : FinState) :
    List Nat × Program × FinState :=
  let c := runSteps cells size prog s
  (c.2.output.reverse, c.1, { c.2 with output := [] })

/-- Run `k` rounds, joining what they wrote. -/
def runRounds (cells : Cells) (size : Nat) :
    Nat → Program → FinState → List Nat × Program × FinState
  | 0, prog, s => ([], prog, s)
  | k + 1, prog, s =>
    let r := runRound cells size prog s
    let r' := runRounds cells size k r.2.1 r.2.2
    (r.1 ++ r'.1, r'.2)

end LeanBF
