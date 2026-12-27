/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.WriteFree

/-!
# Write-Free Tests

Kernel re-assertions that write-free programs leave the output alone, and that
every compiled Minsky program is one.
-/

namespace LeanBF.Tests

open LeanBF

example (A B : Program) : WriteFree (A ++ B) ↔ WriteFree A ∧ WriteFree B :=
  writeFree_append A B

example (cfg : Program × State) (t : State) (h : RunsTo cfg t) (hp : WriteFree cfg.1) :
    t.output = cfg.2.output :=
  runsTo_output_of_writeFree cfg t h hp

example (m : Minsky.Program) : WriteFree (Compiler.compileProgram m) :=
  writeFree_compileProgram m

/-- The condition looks inside loops: a nested `.` is found. -/
example : ¬ WriteFree (parse "+[>[-.]<]") := by
  change ¬ WriteFree [.inc_val, .loop [.inc_ptr, .loop [.dec_val, .write], .dec_ptr]]
  simp only [WriteFree, false_and, not_false_eq_true]

end LeanBF.Tests
