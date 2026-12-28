/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Computability
import LeanBF.Theory.EvalWith
import LeanBF.Theory.Unary.InputOutput
import LeanBF.Theory.Unary.Machine

/-!
# One Bit per Cell Is Enough

Brainfuck computes every `Nat.Partrec` function even when a cell holds only a
bit, reading and writing numbers in unary. `unary_computes` gives one program
per function that works for any cells able to hold `0` and `1`: a bit, a byte
that wraps round, or a natural number.

With primitive recursive cell arithmetic the converse holds too, so all of
these languages compute exactly the same functions. Halting is undecidable for
each of them.

## Main definitions

* `initWith`: A blank tape with `n` `1`s of input.
* `ComputesUnary`: A program computes a function, in unary.
* `onesVal`: The number a row of `1`s stands for.

## Theorems

* `holdsBit_unbounded`: Unbounded cells hold a bit.
* `holdsBit_byte`: So do bytes.
* `holdsBit_bit`: And bits.
* `isPrimrec_byte`: Arithmetic on bytes is primitive recursive.
* `isPrimrec_bit`: So is arithmetic on bits.
* `tapeOf_blank`: The blank tape is two counters at zero.
* `home_begin`: Loading, and setting the machine running.
* `bigStep_program`: The program follows the machine, from input to output.
* `runsTo_of_program`: If the program halts, so does the machine.
* `unary_computes`: One program per function, for all cells at once.
* `replicate_primrec`: Writing a number in unary is primitive recursive.
* `onesVal_eq_some_iff`: Reading one back.
* `onesVal_primrec`: That is primitive recursive too.
* `partrec_of_unary`: A function read off a program's output is computable.
* `partrec_iff_computesUnary`: These cells compute exactly these functions.
* `partrec_iff_byte`: With 8-bit cells.
* `partrec_iff_bit`: With one-bit cells.
* `unary_halting_undecidable`: Halting is undecidable for all such cells.
-/

namespace LeanBF

open Unary

/-- Unbounded cells hold a bit. -/
theorem holdsBit_unbounded : Cells.unbounded.HoldsBit := ⟨rfl, rfl, rfl, rfl⟩

/-- Bytes hold a bit. -/
theorem holdsBit_byte : Cells.byte.HoldsBit := ⟨rfl, rfl, rfl, rfl⟩

/-- Bits hold a bit. -/
theorem holdsBit_bit : Cells.bit.HoldsBit := ⟨rfl, rfl, rfl, rfl⟩

/-- Arithmetic on bytes is primitive recursive. -/
theorem isPrimrec_byte : Cells.byte.IsPrimrec :=
  ⟨Primrec.nat_mod.comp Primrec.succ (Primrec.const 256),
    Primrec.nat_mod.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 255))
      (Primrec.const 256),
    Primrec.nat_mod.comp Primrec.id (Primrec.const 256)⟩

/-- Arithmetic on bits is primitive recursive. -/
theorem isPrimrec_bit : Cells.bit.IsPrimrec :=
  ⟨Primrec.nat_mod.comp Primrec.succ (Primrec.const 2),
    Primrec.nat_mod.comp Primrec.succ (Primrec.const 2),
    Primrec.nat_mod.comp Primrec.id (Primrec.const 2)⟩

/-- A blank tape with `n` `1`s of input. -/
def initWith (n : Nat) : State := { State.mkEmpty with input := List.replicate n 1 }

/-- The program `B` computes `f` in unary: from a blank tape with `n` `1`s of
    input, it halts exactly when `f n` is defined, and it outputs `x` `1`s
    exactly when `f n` is `x`. -/
def ComputesUnary (cells : Cells) (B : Program) (f : Nat →. Nat) : Prop :=
  ∀ n : Nat, ((∃ t, RunsToWith cells (B, initWith n) t) ↔ (f n).Dom) ∧
    ∀ x, (∃ t, RunsToWith cells (B, initWith n) t ∧ t.output = List.replicate x 1) ↔ x ∈ f n

/-- The blank tape is two counters at zero. -/
theorem tapeOf_blank (b : Int) : tapeOf b (fun _ => 0) 0 0 = fun _ => 0 := by
  funext j
  unfold tapeOf
  by_cases h : b < j
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h]
    by_cases h' : j < 0
    · rw [if_pos h', if_neg (by omega)]
    · rw [if_neg h']

section Whole

variable {cells : Cells} (hc : cells.HoldsBit) (m : Minsky.Program) (n : Nat)

include hc

/-- Loading, from the starting state, and setting the machine running. -/
theorem home_begin :
    Home cells (load (base m.length) (2 + 2 * m.length) ++ start m)
      (fun _ => 0, List.replicate n 1, [])
      (loopTape m.length ⟨0, 2 ^ n, 0⟩, [], []) := by
  have hload := home_load hc (b := base m.length) (z := 2 + 2 * m.length) (by omega)
    (by unfold base; omega) n []
  rw [tapeOf_blank] at hload
  exact home_append hload (home_start hc m (2 ^ n) 0 [] [])

/-- The program follows the machine: if it takes `2 ^ n` to `2 ^ x`, the
    program takes `n` to `x`. -/
theorem bigStep_program {u : Minsky.State} {x : Nat}
    (h : Minsky.RunsTo m ⟨0, 2 ^ n, 0⟩ u) (h1 : u.c1 = 2 ^ x) (h2 : u.c2 = 0) :
    ∃ t, BigStep cells (program m) (initWith n) t ∧ t.output = List.replicate x 1 := by
  have hprint := home_print hc (b := base m.length) (ctl := fun _ => 0)
    (by unfold base; omega) rfl rfl [] x []
  have hloop := home_loop hc m h [] []
  unfold stopTape at hloop
  rw [h1, h2] at hloop
  have hall := home_append (home_append (home_begin hc m n) hloop) hprint
  unfold program compile
  rw [← List.append_assoc, ← List.append_assoc]
  exact ⟨_, hall, List.append_nil _⟩

/-- If the program halts, so does the machine. -/
theorem runsTo_of_program {t : State} (h : BigStep cells (program m) (initWith n) t) :
    ∃ u, Minsky.RunsTo m ⟨0, 2 ^ n, 0⟩ u := by
  unfold program compile at h
  rw [← List.append_assoc, ← List.append_assoc] at h
  rcases bigStep_append_inv h _ _ rfl with ⟨v, hv, _⟩
  rcases bigStep_append_inv hv _ _ rfl with ⟨w, hw, hloop⟩
  cases bigStep_deterministic hw (home_begin hc m n)
  exact runsTo_of_loop hc m hloop

end Whole

/-- For every `Nat.Partrec` function there is one program that computes it in
    unary, whatever the cells, as long as they can hold `0` and `1`. -/
theorem unary_computes {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ B : Program, ∀ cells : Cells, cells.HoldsBit → ComputesUnary cells B f := by
  rcases Register.minsky_computes hf with ⟨M, hM⟩
  refine ⟨program M, fun cells hc n => ?_⟩
  have hval : ∀ x ∈ f n,
      ∃ t, RunsToWith cells (program M, initWith n) t ∧ t.output = List.replicate x 1 := by
    intro x hx
    rcases (hM n).2 x hx with ⟨u, hu, h1, h2⟩
    rcases bigStep_program hc M n hu h1 h2 with ⟨t, ht, hout⟩
    exact ⟨t, bigStep_iff_runsToWith.mp ht, hout⟩
  have hdom : (∃ t, RunsToWith cells (program M, initWith n) t) → (f n).Dom :=
    fun ⟨_, ht⟩ => (hM n).1.mp (runsTo_of_program hc M n (bigStep_iff_runsToWith.mpr ht))
  refine ⟨⟨hdom, fun h => ?_⟩, fun x => ⟨?_, hval x⟩⟩
  · rcases hval _ (Part.get_mem h) with ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht, hout⟩
    -- The function has some value here, and the program can only output that.
    rcases Part.dom_iff_mem.mp (hdom ⟨t, ht⟩) with ⟨y, hy⟩
    rcases hval y hy with ⟨t', ht', hout'⟩
    rw [runsToWith_deterministic ht' ht, hout] at hout'
    have hxy := congrArg List.length hout'
    rw [List.length_replicate, List.length_replicate] at hxy
    rw [hxy]
    exact hy

/-- Writing a number in unary is primitive recursive. -/
theorem replicate_primrec : Primrec fun n : Nat => List.replicate n 1 :=
  (Primrec.list_map Primrec.list_range (Primrec.const 1).to₂).of_eq fun n => by
    rw [List.map_const', List.length_range]

/-- The number a row of `1`s stands for, and nothing for any other list. -/
def onesVal (out : List Nat) : Option Nat :=
  if out = List.replicate out.length 1 then some out.length else none

/-- `onesVal` returns `x` exactly on `x` `1`s. -/
theorem onesVal_eq_some_iff (out : List Nat) (x : Nat) :
    onesVal out = some x ↔ out = List.replicate x 1 := by
  unfold onesVal
  constructor
  · intro h
    by_cases hout : out = List.replicate out.length 1
    · rw [if_pos hout] at h
      rwa [Option.some.inj h] at hout
    · rw [if_neg hout] at h
      cases h
  · rintro rfl
    rw [List.length_replicate, if_pos rfl]

/-- Reading a number in unary is primitive recursive. -/
theorem onesVal_primrec : Primrec onesVal :=
  Primrec.ite (Primrec.eq.comp Primrec.id (replicate_primrec.comp Primrec.list_length))
    (Primrec.option_some.comp Primrec.list_length) (Primrec.const none)

/-- A function whose values are what some program outputs, in unary, is
    `Nat.Partrec`. -/
theorem partrec_of_unary {cells : Cells} (hp : cells.IsPrimrec) (B : Program) (f : Nat →. Nat)
    (h : ∀ n x, (∃ t, RunsToWith cells (B, initWith n) t ∧
      t.output = List.replicate x 1) ↔ x ∈ f n) : Nat.Partrec f := by
  have heval : Partrec fun n : Nat => evalWith cells B (List.replicate n 1) :=
    (evalWith_partrec hp).comp (Computable.const B) replicate_primrec.to_comp
  have hval : Partrec₂ fun (_ : Nat) (out : List Nat) => (onesVal out : Part Nat) :=
    (onesVal_primrec.to_comp.comp Computable.snd).ofOption
  refine Partrec.nat_iff.mp ((heval.bind hval).of_eq fun n => Part.ext fun x => ?_)
  refine Iff.trans ?_ (h n x)
  refine Iff.trans ?_ (mem_evalWith_iff cells B (List.replicate n 1) (List.replicate x 1))
  rw [Part.mem_bind_iff]
  constructor
  · rintro ⟨out, hout, hx⟩
    rw [← (onesVal_eq_some_iff out x).mp (Part.mem_ofOption.mp hx)]
    exact hout
  · exact fun hout => ⟨_, hout, Part.mem_ofOption.mpr ((onesVal_eq_some_iff _ x).mpr rfl)⟩

/-- Brainfuck computes exactly the `Nat.Partrec` functions with any cells that
    hold a bit and have primitive recursive arithmetic. -/
theorem partrec_iff_computesUnary {cells : Cells} (hc : cells.HoldsBit) (hp : cells.IsPrimrec)
    (f : Nat →. Nat) : Nat.Partrec f ↔ ∃ B : Program, ComputesUnary cells B f :=
  ⟨fun hf => (unary_computes hf).imp fun _ hB => hB cells hc,
    fun ⟨B, hB⟩ => partrec_of_unary hp B f fun n => (hB n).2⟩

/-- Brainfuck with 8-bit cells computes exactly the `Nat.Partrec` functions. -/
theorem partrec_iff_byte (f : Nat →. Nat) :
    Nat.Partrec f ↔ ∃ B : Program, ComputesUnary .byte B f :=
  partrec_iff_computesUnary holdsBit_byte isPrimrec_byte f

/-- Brainfuck with one-bit cells computes exactly the `Nat.Partrec`
    functions. -/
theorem partrec_iff_bit (f : Nat →. Nat) :
    Nat.Partrec f ↔ ∃ B : Program, ComputesUnary .bit B f :=
  partrec_iff_computesUnary holdsBit_bit isPrimrec_bit f

/-- There is one program whose halting, as its input varies, is undecidable
    with any cells that can hold `0` and `1`. -/
theorem unary_halting_undecidable :
    ∃ B : Program, ∀ cells : Cells, cells.HoldsBit →
      ¬ ComputablePred fun n : Nat => ∃ t, RunsToWith cells (B, initWith n) t := by
  rcases brainfuck_input_halting_undecidable with ⟨A, hA⟩
  -- A computable function defined exactly where `A` halts with unbounded cells.
  have hinput : Computable fun n : Nat => [n] :=
    (Primrec.list_cons.comp Primrec.id (Primrec.const [])).to_comp
  have hf : Partrec fun n : Nat => (evalProg A [n]).map fun _ => 0 :=
    (evalProg_partrec.comp (Computable.const A) hinput).map (Computable.const 0).to₂
  rcases unary_computes (Partrec.nat_iff.mp hf) with ⟨B, hB⟩
  exact ⟨B, fun cells hc h => hA (h.of_eq fun n =>
    ((hB cells hc n).1.trans Iff.rfl).trans (evalProg_dom_iff A [n]))⟩

end LeanBF
