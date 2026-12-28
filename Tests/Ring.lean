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

## Theorems

* `chase_never_halts`: On a blank unbounded tape, `[>+]` runs for ever.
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

/-- On a blank unbounded tape, `[>+]` always finds another cell to set. -/
theorem chase_never_halts {q : Program} {s t : State} (h : BigStep .bit q s t)
    (hq : q = [.loop [.inc_ptr, .inc_val]]) (hcur : s.currentVal = 1)
    (hblank : ∀ j > s.ptr, s.tape j = 0) : False := by
  induction h with
  | nil => cases hq
  | cmd heff => cases hq; cases heff
  | skip h0 => rw [hcur] at h0; cases h0
  | @again _ _ s _ _ _ hbody _ _ ih =>
      cases hq
      rcases hbody with _ | ⟨h₁, _ | ⟨h₂, ⟨⟩⟩⟩
      cases h₁
      cases h₂
      refine ih rfl ?_ fun j hj => ?_
      · change (if s.ptr + 1 = s.ptr + 1 then Cells.bit.incr (s.tape (s.ptr + 1)) else _) = 1
        rw [if_pos rfl, hblank _ (by omega)]
        rfl
      · change j > s.ptr + 1 at hj
        change (if j = s.ptr + 1 then _ else s.tape j) = 0
        rw [if_neg (by omega)]
        exact hblank j (by omega)

/-- So `+[>+]` halts on the ring and not on the unbounded tape. -/
example : ¬ ∃ t, RunsToWith .bit (parse "+[>+]", { State.mkEmpty with input := [] }) t := by
  rintro ⟨t, ht⟩
  rcases bigStep_append_inv (bigStep_iff_runsToWith.mpr ht) [.inc_val]
    [.loop [.inc_ptr, .inc_val]] rfl with ⟨u, hu, hloop⟩
  rcases hu with _ | ⟨h₁, ⟨⟩⟩
  cases h₁
  refine chase_never_halts hloop rfl rfl fun j hj => ?_
  change (0 : Int) < j at hj
  change (if j = 0 then _ else 0) = 0
  rw [if_neg (by omega)]

/-- A halting run on the unbounded tape is the run on every large enough
    ring. -/
example (p : Program) (l : List Nat) (t : State)
    (h : RunsToWith .byte (p, { State.mkEmpty with input := l }) t) :
    ∃ least, ∀ size ≥ least, ∃ r, RingRunsTo .byte (p, blank size l) r ∧ r.output = t.output :=
  ring_of_runsToWith h

/-- `+[]` is back where it was after one step, so it never halts. -/
example : ¬ ∃ t, RingRunsTo .byte (parse "+[]", blank 4 []) t := by
  rw [exists_ringRunsTo_iff, not_exists]
  exact not_halted_of_repeats (i := 1) (d := 0) ⟨by decide, by decide⟩

/-- So does a program whose output grows for ever. -/
example : ¬ ∃ t, RingRunsTo .bit (parse "+[.]", blank 4 []) t := by
  rw [exists_ringRunsTo_iff, not_exists]
  exact not_halted_of_repeats (i := 1) (d := 1) ⟨by decide, by decide⟩

/-- With 8-bit cells halting is undecidable on the unbounded tape and
    decidable on every ring. -/
example : (∃ B : Program, ¬ ComputablePred fun n : Nat =>
      ∃ t, RunsToWith .byte (B, initWith n) t) ∧
    ComputablePred fun c : Program × List Nat × Nat =>
      ∃ t, RingRunsTo .byte (c.1, blank c.2.2 c.2.1) t :=
  ⟨unary_halting_undecidable.imp fun _ h => h _ holdsBit_byte, ring_halting_decidable_byte⟩

/-- Three cells that each hold any number leave halting undecidable, while
    any number of bytes on a ring leave it decidable. -/
example : (∃ B : Program, ¬ ComputablePred fun n : Nat =>
      ∃ t, RingRunsTo .unbounded (B, blank 3 [n]) t) ∧
    ComputablePred fun c : Program × List Nat × Nat =>
      ∃ t, RingRunsTo .byte (c.1, blank c.2.2 c.2.1) t :=
  ⟨ring_halting_undecidable.imp fun _ h => h 3 (Nat.le_refl _), ring_halting_decidable_byte⟩

example : ∃ B, RingComputesFun 3 B fun n => Part.some (n + 1) :=
  (partrec_iff_ring (Nat.le_refl _) _).mp (Nat.Partrec.of_primrec Nat.Primrec.succ)

/-- `[->+<]` always returns the pointer, so it stays in two cells, while `[>]`
    has no such bound. -/
example : disp (parse "[->+<]") = some (0, 0, 1) := by
  rw [show parse "[->+<]" = [.loop [.dec_val, .inc_ptr, .inc_val, .dec_ptr]] from rfl]
  norm_num [disp]

example : disp (parse "[>]") = none := by
  rw [show parse "[>]" = [.loop [.inc_ptr]] from rfl]
  norm_num [disp]

/-- So with bytes, halting of `[->+<]` is decidable from its input. -/
example : ComputablePred fun l : List Nat =>
    ∃ t, RunsToWith .byte (moveTo 1, { State.mkEmpty with input := l }) t :=
  balanced_halting_decidable isPrimrec_byte boundedBy_byte (by
    rw [show disp (moveTo 1) = some (0, 0, 1) by
      rw [show moveTo 1 = [.loop [.dec_val, .inc_ptr, .inc_val, .dec_ptr]] from rfl]
      norm_num [disp]]
    exact Option.some_ne_none _)

/-- One cell can add one, but it cannot double. -/
example : ringOutput .unbounded 20 1 ",+." [4] = some [5] := by decide

example (B : Program) : ¬RingComputesFun 1 B fun n => Part.some (2 * n) :=
  not_ringComputesFun_double B

/-- Two cells can double, but they cannot square. -/
example : ringOutput .unbounded 60 2 ",[->++<]>." [3] = some [6] := by decide

example (B : Program) : ¬RingComputesFun 2 B fun n => Part.some (n * n) :=
  not_ringComputesFun_square B

/-- So three is the least number of cells. -/
example : ¬∀ f : Nat →. Nat, Nat.Partrec f → ∃ B : Program, RingComputesFun 2 B f :=
  fun h => absurd ((ring_universal_iff (by decide)).mp h) (by decide)

/-- One algorithm decides halting on two cells, and there is none for three. -/
example : ComputablePred fun c : Program × List Nat =>
    ∃ t, RingRunsTo .unbounded (c.1, blank 2 c.2) t :=
  two_cells_halting_decidable

example : ¬ComputablePred fun c : Program × List Nat =>
    ∃ t, RingRunsTo .unbounded (c.1, blank 3 c.2) t :=
  fun h => absurd ((ring_halting_decidable_iff (by decide)).mp h) (by decide)

end LeanBF.Tests
