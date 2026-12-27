/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Universal.Machine

/-!
# Universal Machine Tests

Kernel re-assertions that the universal register machine finishes holding a
code's result and nothing else.

## Main definitions

* `finishStart`: A state with a leftover argument, bound, and answer.
-/

namespace LeanBF.Tests

open LeanBF.Register

/-- The finish's five slots, at the addresses the layout claims. -/
example : finishFrag 3 = [Instruction.jzdec 0 4 3, Instruction.jzdec 1 5 4,
    Instruction.jzdec 4 7 6, Instruction.inc 0 5, Instruction.halt] := rfl

/-- A leftover argument `3` and bound `2`, with the answer `5` in `out`. -/
def finishStart : State where
  pc := 0
  regs := fun i => if i = 0 then 3 else if i = 1 then 2 else if i = 4 then 5 else 0

/-- The finish clears both leftovers and moves the answer to register zero. -/
example : (runFor (finishFrag 0) 18 finishStart).map
    (fun s => (s.pc, s.regs 0, s.regs 1, s.regs 4)) = some (4, 5, 0, 0) := by
  decide

/-- Every `Nat.Partrec` function has a machine, which halts exactly where
    the function is defined and then holds its value alone. -/
example (f : Nat →. Nat) (hf : Nat.Partrec f) : ∃ (U : Program), ∀ (n : Nat),
    ((∃ t, RunsTo U (loopState n 0) t) ↔ (f n).Dom) ∧
    ∀ x ∈ f n, ∃ t, RunsTo U (loopState n 0) t ∧ t.regs = resultRegs x :=
  machine_computes hf

/-- One machine halts exactly when a code does. -/
example : ∃ (U : Program), ∀ (c n : Nat),
    (∃ t, RunsTo U (loopState (Nat.pair c n) 0) t) ↔
      (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code c) n).Dom :=
  universal_machine

end LeanBF.Tests
