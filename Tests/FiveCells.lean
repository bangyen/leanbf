/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.FiveCells
import LeanBF.Theory.Ring

/-!
# Five-Cell Compiler Tests

Compiled machines run on five cells, on a ring of just five as on the unbounded
tape.
-/

namespace LeanBF.Tests

open LeanBF RingState

/-- A machine that adds its first counter to its second. -/
example : (let start : RingState := ⟨0, [1, 0, 2, 3, 0], [], []⟩
    let c := (advance .unbounded)^[1500] (Small.compile [.jzdec1 2 1, .inc2 0], start)
    (c.1, c.2.tape)) = ([], [0, 0, 0, 5, 0]) := by
  decide +kernel

/-- With no instructions it stops at once. -/
example : (let start : RingState := ⟨0, [1, 0, 2, 3, 0], [], []⟩
    let c := (advance .unbounded)^[60] (Small.compile [], start)
    (c.1, c.2.tape)) = ([], [0, 0, 2, 3, 0]) := by
  decide +kernel

example (m : Minsky.Program) : Frame (Small.compile m) 0 0 4 := Small.frame_compile m

example (m : Minsky.Program) (x y : Nat) :
    halts (Small.compile m) (simState ⟨0, x, y⟩) ↔ ∃ u, Minsky.RunsTo m ⟨0, x, y⟩ u :=
  Small.small_halts_iff m x y

end LeanBF.Tests
