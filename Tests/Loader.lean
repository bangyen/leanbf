/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Loader

/-!
# Loader Tests

Kernel re-assertions of the power-of-two loader, plus concrete runs from a
blank tape.
-/

namespace LeanBF.Tests

open LeanBF

example : parse "+>>+>>,[-<<[->++<]>[-<+>]>]<<<<" = loadPower := parse_loadPower

example (s : State) (a b c : Nat) :
    RunsTo (doubleLoop, workState s 2 a b c) (workState s 2 0 (b + 2 * a) c) :=
  runsTo_doubleLoop s a b c

example (s : State) (a b c : Nat) :
    RunsTo (returnLoop, workState s 3 a b c) (workState s 3 (a + b) 0 c) :=
  runsTo_returnLoop s a b c

example (s : State) (a c : Nat) :
    RunsTo (powerLoop, workState s 4 a 0 c) (workState s 4 (a * 2 ^ c) 0 0) :=
  runsTo_powerLoop s a c

example (m : Nat) : RunsTo (loadPower, { State.mkEmpty with input := [m] })
    (simState { pc := 0, c1 := 2 ^ m, c2 := 0 }) :=
  runsTo_loadPower m

example (P : Program) (s : State) : halts P s ↔ ∃ t, RunsTo (P, s) t :=
  halts_iff_exists_runsTo P s

example (A B : Program) (s s' : State) (h : RunsTo (A, s) s') :
    halts (A ++ B) s ↔ halts B s' :=
  halts_append_iff B h

example (B : Program) (m : Nat) :
    halts (loadPower ++ B) { State.mkEmpty with input := [m] } ↔
      halts B (simState { pc := 0, c1 := 2 ^ m, c2 := 0 }) :=
  halts_loadPower_iff B m

/-- On input `3` the loader leaves the running flag, `8`, and clear working
    cells, with the pointer back at `0`. -/
example : ((run 200 loadPower { State.mkEmpty with input := [3] }).map fun s =>
    (s.ptr, s.tape 0, s.tape 1, s.tape 2, s.tape 3, s.tape 4))
      = some (0, 1, 0, 8, 0, 0) := by
  decide

/-- On input `0` the outer loop is skipped and the result is `1`. -/
example : ((run 200 loadPower { State.mkEmpty with input := [0] }).map fun s =>
    (s.ptr, s.tape 0, s.tape 2)) = some (0, 1, 1) := by
  decide

end LeanBF.Tests
