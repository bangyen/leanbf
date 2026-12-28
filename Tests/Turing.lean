/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Runner
import LeanBF.Theory.Binary

/-!
# Turing Machine Tests

A small Turing machine run as a Brainfuck program, and the main results
re-asserted.

## Main definitions

* `flip`: A machine that swaps `1` and `2` and goes back to the start.
* `turingOutput`: What the program for `flip` writes.
-/

namespace LeanBF.Tests

open LeanBF Tm Turing

/-- Swap `1` and `2` up to the first blank, then go back to the start. State `1`
    moves on from a symbol already swapped, state `2` goes back, and state `3`
    halts. -/
def flip : TM0.Machine (Fin 3) (Fin 4) := fun q a =>
  match q, a with
  | 0, 0 => some (2, .move .left)
  | 0, 1 => some (1, .write 2)
  | 0, 2 => some (1, .write 1)
  | 1, _ => some (0, .move .right)
  | 2, 0 => some (3, .move .right)
  | 2, _ => some (2, .move .left)
  | 3, _ => none

/-- What the program for `flip` writes, if it halts within `fuel` steps. -/
def turingOutput (cells : Cells) (fuel : Nat) (l : List Nat) : Option (List Nat) :=
  let r := runRounds cells fuel 1 (run flip) (FinState.ofInput l)
  if r.2.1 = [] then some r.1 else none

example : turingOutput .byte 1000 [] = some [] := by decide +kernel
example : turingOutput .byte 3000 [1, 2, 2] = some [2, 1, 1] := by decide +kernel
example : turingOutput .unbounded 3000 [1, 2, 2] = some [2, 1, 1] := by decide +kernel

/-- Its cost is linear in the steps of the machine, with bytes as well. -/
example : ∃ K, ∀ l : List (Fin 3), (∀ a ∈ l, a ≠ 0) → ∀ n d out rest,
    HaltsIn flip n (TM0.init l) d → (∀ a ∈ out, a ≠ 0) →
      d.Tape.right₀ = .mk (out ++ 0 :: rest) →
      ∃ N ≤ K * (n + l.length + out.length + 1), ∃ t,
        RunsIn .byte N (run flip, start l) t ∧ t.output.reverse = out.map Fin.val :=
  (turing_computes exactTo_byte (by decide) (by decide) flip).imp fun _ h l hl => (h l hl).1

/-- One encoding of numbers, as long as their binary digits, serves every partial
    recursive function. -/
example : ∃ (m : Nat) (code : Nat → List (Fin (m + 1))), Function.Injective code ∧
    ∀ n, (code n).length = n.size + 1 :=
  brainfuck_computes_binary.imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1⟩

end LeanBF.Tests
