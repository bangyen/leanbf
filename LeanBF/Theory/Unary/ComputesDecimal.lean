/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Unary.Computes
import LeanBF.Theory.Unary.Decimal

/-!
# Every Computable Function, in Decimal

With cells that can hold a character, bytes included, one program for each
partial recursive function reads a number as ordinary text and writes the
result as ordinary text (`decimal_computes`). Nothing else can be computed that
way (`partrec_iff_computesDecimal`).

The program is `Unary.decimalProgram` for a two-counter machine that computes
`stepFun f`. The machine is given two instructions it never reaches, so that
there is room for the control cells the wrapping borrows.

## Main definitions

* `ComputesDecimal`: A program computes a function on numbers as text.

## Theorems

* `runsTo_of_eq`: Machines that step alike run alike.
* `runsTo_pad`: Spare `halt`s at the end change nothing.
* `panel_stop`: Control cells at zero.
* `home_compile`: The compiled machine, from counters to counters.
* `runsTo_of_compile`: If it halts, so does the machine.
* `home_readAll`: The program up to applying the function.
* `decimal_computes`: One program per function, for all cells at once.
* `partrec_of_decimal`: A function read off a program's text is computable.
* `partrec_iff_computesDecimal`: These cells compute exactly these functions.
* `partrec_iff_decimal_byte`: With 8-bit cells.
* `partrec_iff_decimal`: With unbounded cells.
-/

namespace LeanBF

open Unary

/-- Two machines that step alike and stop alike run alike. -/
theorem runsTo_of_eq {p q : Minsky.Program}
    (h : ∀ pc : Nat, (p : List Minsky.Instruction)[pc]? = (q : List Minsky.Instruction)[pc]? ∨
      ((p : List Minsky.Instruction)[pc]? = some .halt ∨
        (p : List Minsky.Instruction)[pc]? = none) ∧
      ((q : List Minsky.Instruction)[pc]? = some .halt ∨
        (q : List Minsky.Instruction)[pc]? = none))
    {s u : Minsky.State} (hrun : Minsky.RunsTo p s u) : Minsky.RunsTo q s u := by
  induction hrun with
  | halt s hs =>
      rcases h s.pc with he | ⟨_, hq⟩
      · rw [he] at hs
        exact .halt s hs
      · exact .halt s hq
  | step s s' u hstep _ ih =>
      refine .step s s' u ?_ ih
      rcases h s.pc with he | ⟨hp | hp, _⟩
      · unfold Minsky.step at hstep ⊢
        rwa [he] at hstep
      · unfold Minsky.step at hstep
        rw [hp] at hstep
        cases hstep
      · unfold Minsky.step at hstep
        rw [hp] at hstep
        cases hstep

/-- Spare `halt`s at the end of a machine change nothing. -/
theorem runsTo_pad (m : Minsky.Program) (k : Nat) (s u : Minsky.State) :
    Minsky.RunsTo (m ++ List.replicate k .halt) s u ↔ Minsky.RunsTo m s u := by
  have hget : ∀ pc : Nat, pc < m.length ∨
      ((m : List Minsky.Instruction)[pc]? = none ∧
        ((m ++ List.replicate k .halt : List Minsky.Instruction)[pc]? = some .halt ∨
          (m ++ List.replicate k .halt : List Minsky.Instruction)[pc]? = none)) := by
    intro pc
    by_cases h : pc < m.length
    · exact .inl h
    · refine .inr ⟨List.getElem?_eq_none (by omega), ?_⟩
      rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
      by_cases hk : pc - m.length < k
      · rw [if_pos hk]; exact .inl rfl
      · rw [if_neg hk]; exact .inr rfl
  constructor
  · refine runsTo_of_eq fun pc => ?_
    rcases hget pc with h | ⟨h, h'⟩
    · exact .inl (List.getElem?_append_left h)
    · exact .inr ⟨h', .inr h⟩
  · refine runsTo_of_eq fun pc => ?_
    rcases hget pc with h | ⟨h, h'⟩
    · exact .inl (List.getElem?_append_left h).symm
    · exact .inr ⟨.inr h, h'⟩

/-- With the control cells at zero, the tape is that of a stopped machine. -/
theorem panel_stop (k : Nat) (u : Minsky.State) :
    panel (base k) [0, 0, 0, 0, 0, 0] u.c1 u.c2 = stopTape k u := by
  unfold panel stopTape
  rw [show ([0, 0, 0, 0, 0, 0] : List Nat) = List.replicate 6 0 from rfl, row_blank]

section Machine

variable {cells : Cells} (hc : cells.HoldsBit) (m : Minsky.Program)

include hc

/-- The compiled machine, from counters to counters. -/
theorem home_compile {s u : Minsky.State} (hs : s.pc = 0) (h : Minsky.RunsTo m s u)
    (i o : List Nat) :
    Home cells (compile m) (stopTape m.length s, i, o) (stopTape m.length u, i, o) := by
  rcases s with ⟨pc, x, y⟩
  cases hs
  exact home_append (home_start hc m x y i o) (home_loop hc m h i o)

/-- If the compiled machine halts, so does the machine. -/
theorem runsTo_of_compile {x y : Nat} {i o : List Nat} {t : State}
    (h : BigStep cells (compile m) ⟨0, stopTape m.length ⟨0, x, y⟩, i, o⟩ t) :
    ∃ u, Minsky.RunsTo m ⟨0, x, y⟩ u := by
  rcases bigStep_append_inv h _ _ rfl with ⟨v, hv, hloop⟩
  cases bigStep_deterministic hv (home_start hc m x y i o)
  exact runsTo_of_loop hc m hloop

end Machine

/-- The program up to applying the function: `n` has been read, and the machine
    is about to be called on `40 * n + 10`. -/
theorem home_readAll {cells : Cells} {bound : Nat} (hc : cells.ExactTo bound)
    (hbound : 60 ≤ bound) {b : Int} (hb : 6 ≤ b) {f : Nat →. Nat} {c : Program}
    (hcall : Calls cells b f c) {rest : List Nat} (hrest : rest = [] ∨ ∃ r, rest = 10 :: r)
    (n : Nat) :
    Home cells (readNumber b c ++ (incsAt 3 10 ++ addExponent b))
      (fun _ => 0, decimalText n ++ rest, [])
      (panel b [0, 0, 0, 0, 0, 0] (2 ^ (40 * n + 10)) 0, rest.tail, []) := by
  have hbit := holdsBit_of_exactTo hc (by omega)
  have hinc := home_incRight hbit (b := b) (x := 0) (y := 0)
    (ctl := row (fun _ => 0) 0 [0, 0, 0, 0, 0, 0]) (by omega) (row_end (show 6 ≤ b from hb))
    (decimalText n ++ rest) []
  rw [show ([0, 0, 0, 0, 0, 0] : List Nat) = List.replicate 6 0 from rfl, row_blank,
    tapeOf_blank, ← row_blank 0 6] at hinc
  have hdigits := home_readDigits hc hbound hb hcall hrest [] (decimalDigits n).reverse 0 0
    (stepFun_read f 0 (d := 0) (by omega))
    fun d hd => decimalDigits_lt n d (List.mem_reverse.mp hd)
  rw [decimalValue_digits, List.map_reverse, ← decimalText_eq] at hdigits
  have hread := home_append hinc (home_append
    (panel_incs (l := [0, 0, 0, 0, 0, 0]) (n := 2) (k := 1) _ [] hc 1
      (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega)) hdigits)
  rw [row_blank] at hread
  exact home_append hread (home_append
    (panel_incs (l := [0, 0, 0, 0, 0, 0]) (n := 3) (k := 10) _ [] hc 10
      (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega))
    (home_addExponent hc hbound hb (40 * n) 10 0 (by omega) _ []))

/-- The program `B` computes `f` in decimal: given the text of `n` on a blank
    tape, it halts exactly when `f n` is defined, and it writes the text of `x`
    exactly when `f n` is `x`. -/
def ComputesDecimal (cells : Cells) (B : Program) (f : Nat →. Nat) : Prop :=
  ∀ n : Nat,
    ((∃ t, RunsToWith cells (B, { State.mkEmpty with input := decimalText n }) t) ↔ (f n).Dom) ∧
    ∀ x, (∃ t, RunsToWith cells (B, { State.mkEmpty with input := decimalText n }) t ∧
      t.output.reverse = decimalText x) ↔ x ∈ f n

/-- For every `Nat.Partrec` function there is one program that computes it in
    decimal, whatever the cells, as long as they are exact up to `60`. -/
theorem decimal_computes {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ B : Program, ∀ (cells : Cells) (bound : Nat), cells.ExactTo bound → 60 ≤ bound →
      ComputesDecimal cells B f := by
  rcases Register.minsky_computes (stepFun_partrec hf) with ⟨M, hM⟩
  let m : Minsky.Program := M ++ List.replicate 2 .halt
  have hlen : m.length = M.length + 2 := List.length_append
  have hb : 6 ≤ base m.length := by unfold base; omega
  refine ⟨decimalProgram m, fun cells bound hc hbound n => ?_⟩
  have hbit := holdsBit_of_exactTo hc (show 1 ≤ bound by omega)
  have hcall : Calls cells (base m.length) f (compile m) := by
    intro s x hx i o
    rcases (hM s).2 x hx with ⟨u, hu, h1, h2⟩
    have h := home_compile hbit m rfl ((runsTo_pad M 2 _ _).mpr hu) i o
    rw [← panel_stop, ← panel_stop, h1, h2] at h
    exact h
  have hread := home_readAll hc hbound hb hcall (.inl rfl) n
  rw [List.append_nil] at hread
  have hval : ∀ x ∈ f n, ∃ t,
      RunsToWith cells (decimalProgram m, { State.mkEmpty with input := decimalText n }) t ∧
        t.output.reverse = decimalText x := by
    intro x hx
    have hwrite := home_writeDigits hc hbound hb hcall [] (decimalDigits x)
      (decimalDigits_lt x) []
    rw [List.append_nil] at hwrite
    have hall := home_append hread (home_append (hcall _ _ (stepFun_apply f n x hx) [] [])
      (home_append (panel_incs (l := [0, 0, 0, 0, 0, 0]) (n := 2) (k := 1) [] [] hc 1
        (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega)) hwrite))
    exact ⟨_, bigStep_iff_runsToWith.mp hall, (decimalText_eq x).symm⟩
  have hdom : (∃ t, RunsToWith cells (decimalProgram m,
      { State.mkEmpty with input := decimalText n }) t) → (f n).Dom := by
    rintro ⟨t, ht⟩
    rcases bigStep_append_inv (bigStep_iff_runsToWith.mpr ht) _ _ rfl with ⟨v, hv, hmore⟩
    cases bigStep_deterministic hv hread
    rcases bigStep_append_inv hmore _ _ rfl with ⟨w, hw, _⟩
    have hstop := panel_stop m.length ⟨0, 2 ^ (40 * n + 10), 0⟩
    change BigStep cells _ ⟨0, panel (base m.length) [0, 0, 0, 0, 0, 0]
      (2 ^ (40 * n + 10)) 0, _, _⟩ _ at hw
    rw [hstop] at hw
    rcases runsTo_of_compile hbit m hw with ⟨u, hu⟩
    exact stepFun_dom f ((hM _).1.mp ⟨u, (runsTo_pad M 2 _ _).mp hu⟩)
  refine ⟨⟨hdom, fun h => ?_⟩, fun x => ⟨?_, hval x⟩⟩
  · rcases hval _ (Part.get_mem h) with ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht, hout⟩
    -- The function has some value here, and the program can only write that.
    rcases Part.dom_iff_mem.mp (hdom ⟨t, ht⟩) with ⟨y, hy⟩
    rcases hval y hy with ⟨t', ht', hout'⟩
    rw [runsToWith_deterministic ht' ht, hout] at hout'
    have hxy := congrArg (fun l => digitsVal l.reverse) hout'
    change digitsVal (decimalText x).reverse = digitsVal (decimalText y).reverse at hxy
    rw [digitsVal_text, digitsVal_text] at hxy
    rw [hxy]
    exact hy

/-- A function that some program computes in decimal is `Nat.Partrec`. -/
theorem partrec_of_decimal {cells : Cells} (hp : cells.IsPrimrec) {B : Program} {f : Nat →. Nat}
    (h : ComputesDecimal cells B f) : Nat.Partrec f := by
  have heval : Partrec fun n : Nat => evalWith cells B (decimalText n) :=
    (evalWith_partrec hp).comp (Computable.const B) decimalText_primrec.to_comp
  refine Partrec.nat_iff.mp ((heval.map (digitsVal_primrec.comp Primrec.snd).to_comp.to₂).of_eq
    fun n => Part.ext fun x => ?_)
  rw [Part.mem_map_iff]
  constructor
  · rintro ⟨out, hout, rfl⟩
    rcases (mem_evalWith_iff cells B _ out).mp hout with ⟨t, ht, rfl⟩
    rcases Part.dom_iff_mem.mp ((h n).1.mp ⟨t, ht⟩) with ⟨y, hy⟩
    rcases ((h n).2 y).mpr hy with ⟨t', ht', hout'⟩
    rw [runsToWith_deterministic ht ht', ← List.reverse_reverse t'.output, hout', digitsVal_text]
    exact hy
  · intro hx
    rcases ((h n).2 x).mpr hx with ⟨t, ht, hout⟩
    refine ⟨t.output, (mem_evalWith_iff cells B _ _).mpr ⟨t, ht, rfl⟩, ?_⟩
    rw [← List.reverse_reverse t.output, hout, digitsVal_text]

/-- Brainfuck that reads and writes decimal numbers computes exactly the
    `Nat.Partrec` functions, with any cells that are exact up to `60` and have
    primitive recursive arithmetic. -/
theorem partrec_iff_computesDecimal {cells : Cells} {bound : Nat} (hc : cells.ExactTo bound)
    (hbound : 60 ≤ bound) (hp : cells.IsPrimrec) (f : Nat →. Nat) :
    Nat.Partrec f ↔ ∃ B : Program, ComputesDecimal cells B f :=
  ⟨fun hf => (decimal_computes hf).imp fun _ hB => hB cells bound hc hbound,
    fun ⟨_, hB⟩ => partrec_of_decimal hp hB⟩

/-- Brainfuck with 8-bit cells, reading and writing decimal numbers, computes
    exactly the `Nat.Partrec` functions. -/
theorem partrec_iff_decimal_byte (f : Nat →. Nat) :
    Nat.Partrec f ↔ ∃ B : Program, ComputesDecimal .byte B f :=
  partrec_iff_computesDecimal exactTo_byte (by omega) isPrimrec_byte f

/-- The same with unbounded cells. -/
theorem partrec_iff_decimal (f : Nat →. Nat) :
    Nat.Partrec f ↔ ∃ B : Program, ComputesDecimal .unbounded B f :=
  partrec_iff_computesDecimal (exactTo_unbounded 60) (Nat.le_refl _) isPrimrec_unbounded f

end LeanBF
