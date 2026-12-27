/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Core.Runner

/-!
# The `leanbf` Command

Runs a Brainfuck source file on the verified machine: input comes from
standard input and output goes to standard output, one byte to a number.

The work is `LeanBF.runRound`, whose correctness is
`LeanBF.runRounds_correct`. What this file adds is only reading and writing.

Cells hold natural numbers of any size unless `--wrap` asks for bytes, which
wrap round at both ends. Either way a number written is reduced to a byte.

## Main definitions

* `usage`: The help text.
* `stepsPerRound`: How many steps to run between writes.
* `readBytes`: Everything left on a stream.
* `runProgram`: Run a program, writing its output as it goes.
* `runFile`: Run the program in a file.
* `main`: The command.
-/

open LeanBF

/-- The help text. -/
def usage : String :=
  "usage: leanbf [--wrap] FILE\n\n\
  Run a Brainfuck program. ',' reads a byte of standard input, or 0 at its end,\n\
  and '.' writes a byte to standard output.\n\n\
  Cells are unbounded natural numbers: '+' never wraps, and '-' leaves 0 at 0.\n\
  With --wrap they are bytes: '+' takes 255 to 0, and '-' takes 0 to 255."

/-- How many steps to run between writes. -/
def stepsPerRound : Nat := 65536

/-- Everything left on a stream. -/
def readBytes (stream : IO.FS.Stream) : IO ByteArray := do
  let mut bytes := ByteArray.empty
  repeat
    let chunk ← stream.read 65536
    if chunk.isEmpty then break
    bytes := bytes ++ chunk
  return bytes

/-- Run a program until it halts, writing its output after each round. -/
def runProgram (cells : Cells) (prog : Program) (input : List Nat) : IO Unit := do
  let stdout ← IO.getStdout
  let mut prog := prog
  let mut state := FinState.ofInput input
  repeat
    let (written, prog', state') := runRound cells stepsPerRound prog state
    unless written.isEmpty do
      stdout.write (ByteArray.mk (written.map Nat.toUInt8).toArray)
      stdout.flush
    if prog'.isEmpty then break
    prog := prog'
    state := state'

/-- Run the program in a file, returning the exit code. -/
def runFile (cells : Cells) (path : String) : IO UInt32 := do
  try
    -- Source files need not be valid UTF-8, and only ASCII matters here.
    let bytes ← IO.FS.readBinFile path
    let source := bytes.toList.map fun b => Char.ofNat b.toNat
    unless bracketsBalanced 0 source do
      IO.eprintln s!"leanbf: {path}: unmatched bracket"
      return 1
    -- Without a ',' there is no reason to wait for input.
    let input ← if source.contains ',' then readBytes (← IO.getStdin) else pure .empty
    runProgram cells (parse (String.ofList source)) (input.toList.map UInt8.toNat)
    return 0
  catch e =>
    IO.eprintln s!"leanbf: {e}"
    return 1

/-- Run the program in the file named on the command line. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] =>
    IO.println usage
    return 0
  | ["--wrap", path] => runFile .byte path
  | [path] =>
    if path.startsWith "--" then
      IO.eprintln usage
      return 2
    runFile .unbounded path
  | _ =>
    IO.eprintln usage
    return 2
