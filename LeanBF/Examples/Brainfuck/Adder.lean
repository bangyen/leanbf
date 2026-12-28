/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.Blocks
import LeanBF.Theory.Cells
import LeanBF.Theory.Determinism

/-!
# Adder

The program `,>,[-<+>]<.`, which reads two numbers and writes their sum. It is
put together from `Theory.Blocks`: two reads, `moveTo (-1)` and a write, each
with its own theorem, joined by `bigStep_append`.

`bigStep_adder` covers any cells, so the sum comes out the way the cells add:
exactly with unbounded cells, and modulo `256` with bytes.

## Main definitions

* `adder`: The program, as a sequence of blocks.

## Theorems

* `parse_adder`: It is what `,>,[-<+>]<.` parses to.
* `bigStep_adder`: What it writes, with any cells.
* `adder_runs`: With unbounded cells it writes the sum.
* `adder_runs_byte`: With bytes it writes the sum modulo `256`.
* `adder_output`: It writes nothing else.
-/

namespace LeanBF.Examples

open LeanBF
open Function (update)

/-- The adder, as a sequence of blocks. -/
def adder : Program :=
  [.read] ++ (Compiler.movePtr 0 1 ++ ([.read] ++ (moveTo (-1) ++
    (Compiler.movePtr 1 0 ++ [.write]))))

/-- The adder is what its source parses to. -/
theorem parse_adder : parse ",>,[-<+>]<." = adder := by
  rfl

/-- With any cells, the adder applies `+` to the first number as many times as
    the second one counts, and writes the result. -/
theorem bigStep_adder {cells : Cells} (a b : Nat) (h : cells.CountsDown (cells.store b)) :
    ∃ t, BigStep cells adder { State.mkEmpty with input := [a, b] } t ∧
      t.output = [cells.incr^[cells.store b] (cells.store a)] := by
  let T₁ : Int → Nat := update (fun _ => 0) 0 (cells.store a)
  let T₂ : Int → Nat := update T₁ 1 (cells.store b)
  have ha : T₂ (1 + -1) = cells.store a := rfl
  have hb : T₂ 1 = cells.store b := Function.update_self _ _ _
  have hadd := bigStep_moveTo (cells := cells) (p := 1) (d := -1) (T := T₂) (by omega)
    (by rwa [hb]) [] []
  rw [ha, hb] at hadd
  refine ⟨_, bigStep_append (bigStep_read cells 0 (fun _ => 0) [a, b] [])
    (bigStep_append (bigStep_movePtr cells 0 1 T₁ [b] [])
      (bigStep_append (bigStep_read cells 1 T₁ [b] []) (bigStep_append hadd
        (bigStep_append (bigStep_movePtr cells 1 0 _ [] []) (bigStep_write cells 0 _ [] []))))),
    ?_⟩
  exact congrArg (fun x => [x]) (Function.update_self _ _ _)

/-- With unbounded cells the adder halts and writes the sum. -/
theorem adder_runs (a b : Nat) :
    ∃ t, RunsTo (adder, { State.mkEmpty with input := [a, b] }) t ∧ t.output = [a + b] := by
  rcases bigStep_adder a b (countsDown_unbounded b) with ⟨t, ht, hout⟩
  refine ⟨t, (runsToWith_unbounded_iff _ _).mp (bigStep_iff_runsToWith.mp ht), ?_⟩
  rw [hout]
  exact congrArg (fun x => [x]) (iterate_incr_unbounded a b)

/-- With 8-bit cells the adder halts and writes the sum modulo `256`. -/
theorem adder_runs_byte (a b : Nat) :
    ∃ t, RunsToWith .byte (adder, { State.mkEmpty with input := [a, b] }) t ∧
      t.output = [(a + b) % 256] := by
  have hlt : ∀ n, Cells.byte.store n < 256 := fun n => Nat.mod_lt n (by omega)
  rcases bigStep_adder a b (countsDown_byte (hlt b)) with ⟨t, ht, hout⟩
  refine ⟨t, bigStep_iff_runsToWith.mp ht, ?_⟩
  rw [hout, iterate_incr_byte (hlt a)]
  exact congrArg (fun x => [x]) (Nat.add_mod a b 256).symm

/-- The sum is all the adder can write: no run of it ends any other way. -/
theorem adder_output (a b : Nat) (t : State)
    (h : RunsTo (adder, { State.mkEmpty with input := [a, b] }) t) : t.output = [a + b] := by
  rcases adder_runs a b with ⟨t', ht', hout⟩
  rw [runsTo_deterministic _ _ _ h ht']
  exact hout

end LeanBF.Examples
