/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.Runner

/-!
# Cell Arithmetic Tests

Bytes wrap at both ends and unbounded cells do not, and each kind of cell is
run on programs that tell them apart.
-/

namespace LeanBF.Tests

open LeanBF

example : Cells.byte.incr 255 = 0 := by decide
example : Cells.byte.decr 0 = 255 := by decide
example : Cells.byte.incr 7 = 8 := by decide
example : Cells.byte.decr 7 = 6 := by decide
example : Cells.byte.store 300 = 44 := by decide

/-- A byte cell never holds more than a byte. -/
example (n : Nat) : Cells.byte.incr n < 256 ∧ Cells.byte.decr n < 256 ∧ Cells.byte.store n < 256 :=
  ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩

/-- On a byte, `-` always undoes `+`, and `+` always undoes `-`. -/
example (n : Nat) (h : n < 256) : Cells.byte.decr (Cells.byte.incr n) = n := by
  change ((n + 1) % 256 + 255) % 256 = n
  omega

example (n : Nat) (h : n < 256) : Cells.byte.incr (Cells.byte.decr n) = n := by
  change ((n + 255) % 256 + 1) % 256 = n
  omega

/-- A bit is flipped by `+` and `-` alike. -/
example : Cells.bit.incr = Cells.bit.decr := rfl
example : (runRounds .bit 10 1 (parse "-.+.") (FinState.ofInput [])).1 = [1, 0] := by decide

/-- `-` at `0` is where the two differ first. -/
example : (runRounds .byte 10 1 (parse "-.") (FinState.ofInput [])).1 = [255] := by decide
example : (runRounds .unbounded 10 1 (parse "-.") (FinState.ofInput [])).1 = [0] := by decide

/-- Unbounded cells are the semantics the computability theorems use. -/
example (p : Program) (s : State) : stepWith .unbounded p s = step p s :=
  stepWith_unbounded p s

/-- With `--wrap`, the command writes the output of the byte machine's run. -/
example (p : Program) (l : List Nat) (k : Nat)
    (h : (runRounds .byte 65536 k p (FinState.ofInput l)).2.1 = []) :
    ∃ t, RunsToWith .byte (p, { State.mkEmpty with input := l }) t ∧
      t.output.reverse = (runRounds .byte 65536 k p (FinState.ofInput l)).1 :=
  (runRoundsWith_correct .byte (by omega) p l _).mp ⟨k, h, rfl⟩

end LeanBF.Tests
