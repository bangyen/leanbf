/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.BigStep

/-!
# Whole-Run Tests

`BigStep` built and taken apart by hand, with cells of each kind.
-/

namespace LeanBF.Tests

open LeanBF

/-- `[-]` on a cell holding `1` runs its body once and leaves `0`. -/
example : ∃ t, BigStep .bit (parse "[-]") ⟨0, fun _ => 1, [], []⟩ t ∧ t.currentVal = 0 :=
  ⟨_, .again Nat.one_ne_zero (.cmd rfl (.nil _)) (.skip rfl (.nil _)), rfl⟩

/-- `[]` never gets past a cell that is not zero, so it has no run. -/
example (t : State) : ¬ BigStep .byte (parse "[]") ⟨0, fun _ => 1, [], []⟩ t := by
  intro h
  generalize hp : parse "[]" = p at h
  generalize hs : (⟨0, fun _ => 1, [], []⟩ : State) = s at h
  induction h with
  | nil => cases hp
  | cmd h => cases hp; cases h
  | skip h => cases hp; subst hs; cases h
  | again _ hbody _ _ ih => cases hp; cases hbody; exact ih rfl hs

/-- What a sequence does is what its parts do in turn. -/
example (cells : Cells) (p q : Program) (s t : State) :
    BigStep cells (p ++ q) s t ↔ ∃ u, BigStep cells p s u ∧ BigStep cells q u t :=
  ⟨fun h => bigStep_append_inv h p q rfl, fun ⟨_, hp, hq⟩ => bigStep_append hp hq⟩

end LeanBF.Tests
