/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Compiler
import LeanBF.Theory.Semantics

/-!
# Programs That Write Nothing

`WriteFree` says a program contains no `.` at any depth, loop bodies
included. It is a condition on the text of the program, so it is checked once
rather than per run, and it is preserved by `step`: unrolling a loop only
copies instructions already there. A run of such a program therefore leaves
the output stream as it found it.

Every compiled Minsky program is write-free, the compiler never emitting a
`.`. That is what lets a suffix that prints a result claim the whole output.

## Main definitions

* `WriteFree`: A program with no `.` at any depth.

## Theorems

* `writeFree_append`: An append is write-free when both parts are.
* `writeFree_replicate`: Repeating a write-free instruction.
* `step_writeFree`: A step keeps a program write-free and the output fixed.
* `runsTo_output_of_writeFree`: A write-free run leaves the output alone.
* `writeFree_movePtr`: `movePtr` is write-free.
* `writeFree_clearHere`: `clearHere` is write-free.
* `writeFree_setHere`: `setHere` is write-free.
* `writeFree_ifZeroElse`: The conditional is write-free when its bodies are.
* `writeFree_compileInstr`: A compiled instruction is write-free.
* `writeFree_window`: A dispatch window is write-free when its block is.
* `writeFree_compileProgram`: Every compiled program is write-free.
-/

namespace LeanBF

/-- A program with no `.` instruction, inside loops or out. -/
def WriteFree : Program → Prop
  | [] => True
  | i :: rest =>
    match i with
    | .write => False
    | .loop body => WriteFree body ∧ WriteFree rest
    | _ => WriteFree rest

/-- An append is write-free exactly when both parts are. -/
theorem writeFree_append (A B : Program) :
    WriteFree (A ++ B) ↔ WriteFree A ∧ WriteFree B := by
  induction A with
  | nil => simp only [List.nil_append, WriteFree, true_and]
  | cons i rest ih =>
    cases i <;> simp only [List.cons_append, WriteFree, ih, false_and, and_assoc]

/-- Repeating an instruction that is write-free on its own. -/
theorem writeFree_replicate (i : Instruction) (h : WriteFree [i]) (n : Nat) :
    WriteFree (List.replicate n i) := by
  induction n with
  | zero => simp only [List.replicate_zero, WriteFree]
  | succ n ih =>
    rw [List.replicate_succ, ← List.singleton_append, writeFree_append]
    exact ⟨h, ih⟩

/-- A step out of a write-free program leaves a write-free program and the
    same output. -/
theorem step_writeFree (p : Program) (s : State) (p' : Program) (s' : State)
    (hp : WriteFree p) (h : step p s = some (p', s')) :
    WriteFree p' ∧ s'.output = s.output := by
  cases p with
  | nil => rw [step_empty] at h; cases h
  | cons i rest =>
    cases i with
    | write => simp only [WriteFree] at hp
    | read =>
      simp only [WriteFree] at hp
      simp only [step] at h
      cases hin : s.input with
      | nil => rw [hin] at h; cases h; exact ⟨hp, rfl⟩
      | cons x xs => rw [hin] at h; cases h; exact ⟨hp, rfl⟩
    | loop body =>
      simp only [WriteFree] at hp
      simp only [step] at h
      by_cases hz : s.currentVal = 0
      · rw [if_pos hz] at h; cases h; exact ⟨hp.2, rfl⟩
      · rw [if_neg hz] at h
        cases h
        exact ⟨by simp only [writeFree_append, WriteFree, hp, and_self], rfl⟩
    | _ => simp only [WriteFree] at hp; cases h; exact ⟨hp, rfl⟩

/-- A run of a write-free program leaves the output stream as it found it. -/
theorem runsTo_output_of_writeFree (cfg : Program × State) (t : State) (h : RunsTo cfg t)
    (hp : WriteFree cfg.1) : t.output = cfg.2.output := by
  induction h with
  | halt s => rfl
  | step p s s' p' s_final hstep _ ih =>
    rcases step_writeFree p s p' s' hp hstep with ⟨hp', hout⟩
    exact (ih hp').trans hout

theorem writeFree_movePtr (i j : Int) : WriteFree (Compiler.movePtr i j) := by
  unfold Compiler.movePtr
  split_ifs
  · exact writeFree_replicate _ (by simp only [WriteFree]) _
  · exact writeFree_replicate _ (by simp only [WriteFree]) _

theorem writeFree_clearHere : WriteFree Compiler.clearHere := by
  simp only [Compiler.clearHere, WriteFree, and_self]

theorem writeFree_setHere (n : Nat) : WriteFree (Compiler.setHere n) :=
  (writeFree_append _ _).mpr
    ⟨writeFree_clearHere, writeFree_replicate _ (by simp only [WriteFree]) _⟩

/-- The conditional adds no `.` of its own. -/
theorem writeFree_ifZeroElse (test s1 s2 s3 s4 : Nat) (thenBody elseBody : Program)
    (hthen : WriteFree thenBody) (helse : WriteFree elseBody) :
    WriteFree (Compiler.ifZeroElse test s1 s2 s3 s4 thenBody elseBody) := by
  simp only [Compiler.ifZeroElse, writeFree_append, WriteFree, writeFree_movePtr,
    writeFree_clearHere, hthen, helse, and_self]

theorem writeFree_compileInstr (instr : Minsky.Instruction) :
    WriteFree (Compiler.compileInstr instr) := by
  cases instr with
  | inc1 next =>
    simp only [Compiler.compileInstr, writeFree_append, WriteFree, writeFree_movePtr,
      writeFree_setHere, and_self]
  | inc2 next =>
    simp only [Compiler.compileInstr, writeFree_append, WriteFree, writeFree_movePtr,
      writeFree_setHere, and_self]
  | halt =>
    simp only [Compiler.compileInstr, writeFree_append, writeFree_movePtr,
      writeFree_clearHere, and_self]
  | jzdec1 z nz =>
    simp only [Compiler.compileInstr, writeFree_append, writeFree_movePtr, true_and, and_true]
    exact writeFree_ifZeroElse _ _ _ _ _ _ _
      (by simp only [writeFree_append, writeFree_movePtr, writeFree_setHere, and_self])
      (by simp only [writeFree_append, WriteFree, writeFree_movePtr, writeFree_setHere,
        and_self])
  | jzdec2 z nz =>
    simp only [Compiler.compileInstr, writeFree_append, writeFree_movePtr, true_and, and_true]
    exact writeFree_ifZeroElse _ _ _ _ _ _ _
      (by simp only [writeFree_append, writeFree_movePtr, writeFree_setHere, and_self])
      (by simp only [writeFree_append, WriteFree, writeFree_movePtr, writeFree_setHere,
        and_self])

theorem writeFree_window (block : Program) (hb : WriteFree block) :
    WriteFree (Compiler.window block) := by
  refine writeFree_ifZeroElse _ _ _ _ _ _ _ ?_ (by simp only [WriteFree])
  simp only [writeFree_append, writeFree_movePtr, true_and, and_true]
  exact writeFree_ifZeroElse _ _ _ _ _ _ _
    (by simp only [writeFree_append, WriteFree, writeFree_movePtr, hb, and_self])
    (by simp only [WriteFree])

/-- The compiler never emits a `.`. -/
theorem writeFree_compileProgram (m : Minsky.Program) :
    WriteFree (Compiler.compileProgram m) := by
  have hflat : WriteFree
      (List.flatten (m.map (Compiler.window ∘ Compiler.compileInstr))) := by
    induction m with
    | nil => simp only [List.map_nil, List.flatten_nil, WriteFree]
    | cons i rest ih =>
      rw [List.map_cons, List.flatten_cons, writeFree_append]
      exact ⟨writeFree_window _ (writeFree_compileInstr i), ih⟩
  simp only [Compiler.compileProgram, WriteFree, writeFree_append, writeFree_movePtr,
    writeFree_clearHere, hflat, true_and, and_true]
  exact writeFree_ifZeroElse _ _ _ _ _ _ _
    (by simp only [writeFree_append, writeFree_movePtr, writeFree_clearHere, and_self])
    (by simp only [WriteFree])

end LeanBF
