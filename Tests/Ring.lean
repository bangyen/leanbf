/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser
import LeanBF.Theory.Ring

/-!
# Ring Tests

Programs on small rings, one that halts only because the tape is a ring, and
one shown never to halt by its repetition.

## Main definitions

* `ringOutput`: What a program writes on a ring, if it halts in time.
-/

namespace LeanBF.Tests

open LeanBF RingState

/-- What a program writes on a blank ring, if it halts within `fuel` steps. -/
def ringOutput (cells : Cells) (fuel size : Nat) (src : String) (l : List Nat) :
    Option (List Nat) :=
  let r := (advance cells)^[fuel] (parse src, blank size l)
  if r.1 = [] then some r.2.output.reverse else none

/-- Both ends of the tape are joined. -/
example : ringOutput .byte 20 3 "+>>>." [] = some [1] := by decide
example : ringOutput .byte 20 3 "<+>>>." [] = some [1] := by decide
example : ringOutput .byte 20 4 "+>>>." [] = some [0] := by decide

/-- Input, output and loops work as they do on the unbounded tape. -/
example : ringOutput .byte 60 2 ",>,[-<+>]<." [2, 3] = some [5] := by decide

/-- `+[>+]` halts here, on reaching the first cell again and clearing it. On
    an unbounded tape there is always another blank cell to set. -/
example : ringOutput .bit 20 2 "+[>+]" [] = some [] := by decide

/-- `+[]` is back where it was after one step, so it never halts. -/
example : ¬ ∃ t, RingRunsTo .byte (parse "+[]", blank 5 []) t := by
  rw [exists_ringRunsTo_iff, not_exists]
  exact not_halted_of_repeats (i := 1) (d := 0) ⟨by decide, by decide⟩

/-- So does a program whose output grows for ever. -/
example : ¬ ∃ t, RingRunsTo .bit (parse "+[.]", blank 5 []) t := by
  rw [exists_ringRunsTo_iff, not_exists]
  exact not_halted_of_repeats (i := 1) (d := 1) ⟨by decide, by decide⟩

/-- With 8-bit cells halting is undecidable on the unbounded tape and
    decidable on every ring. -/
example : (∃ B : Program, ¬ ComputablePred fun n : Nat =>
      ∃ t, RunsToWith .byte (B, initWith n) t) ∧
    ComputablePred fun c : Program × List Nat × Nat =>
      ∃ t, RingRunsTo .byte (c.1, blank c.2.2 c.2.1) t :=
  ⟨unary_halting_undecidable.imp fun _ h => h _ holdsBit_byte, ring_halting_decidable_byte⟩

end LeanBF.Tests
