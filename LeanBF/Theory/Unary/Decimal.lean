/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.DecimalCompiler
import LeanBF.Theory.DigitMachine
import LeanBF.Theory.ReadDecimal
import LeanBF.Theory.Unary.InputOutput

/-!
# Decimal Input and Output

What the blocks of `Core.DecimalCompiler` do. The machine they call is any
program `c` that takes `2 ^ s` to `2 ^ x` whenever `stepFun f` takes `s` to
`x`, leaving the control cells at zero (`Calls`).

`panel` is `tapeOf` with the control cells given as a list, so that a step
changes one entry of the list.

## Main definitions

* `panel`: The control cells as a list, with a counter on each side.
* `Calls`: A program computes `stepFun f` on exponents.

## Theorems

* `holdsBit_of_exactTo`: Exact cells hold a bit.
* `home_incs`: Adding a constant to a cell.
* `home_decs`: Subtracting a constant from a cell.
* `home_countLoop`: A loop that counts down.
* `panel_cell`: Reading a control cell.
* `panel_update`: Writing a control cell.
* `row_end`: The control cells after the list are at zero.
* `panel_right`: The cell that says whether the right-hand counter is zero.
* `panel_incs`: Adding a constant to a control cell.
* `panel_decs`: Subtracting a constant from a control cell.
* `panel_read`: Reading a character into a control cell.
* `home_addExponent`: Doubling adds to the exponent.
* `home_readDigits`: Reading the rest of a number.
* `home_countRound`: One step of the count from `13`.
* `home_remainder`: The remainder modulo `13`.
* `home_writeChar`: Writing a digit.
* `home_writeDigits`: Writing the digits left.
-/

namespace LeanBF

/-- Cells exact beyond `1` can hold a bit. -/
theorem holdsBit_of_exactTo {cells : Cells} {bound : Nat} (hc : cells.ExactTo bound)
    (hb : 1 ≤ bound) : cells.HoldsBit :=
  ⟨hc.incr_eq 0 hb, hc.decr_eq 0 hb, hc.store_eq 0 (Nat.zero_le _), hc.store_eq 1 hb⟩

namespace Unary

open Function (update)

variable {cells : Cells} {bound : Nat}

/-- Adding a constant to a cell. -/
theorem home_incs (hc : cells.ExactTo bound) (z : Int) (T : Int → Nat) (i o : List Nat) (k : Nat)
    (h : T z + k ≤ bound) : Home cells (incsAt z k) (T, i, o) (update T z (T z + k), i, o) := by
  refine home_atCell (show BigStep cells _ ⟨z, T, i, o⟩ ⟨z, update T z (T z + k), i, o⟩ from ?_)
  induction k with
  | zero => rw [Nat.add_zero, Function.update_eq_self]; exact .nil _
  | succ k ih =>
      have hstep := bigStep_inc cells z (update T z (T z + k)) i o
      rw [Function.update_self, Function.update_idem, hc.incr_eq _ (by omega)] at hstep
      rw [List.replicate_succ']
      exact bigStep_append (ih (by omega)) hstep

/-- Subtracting a constant from a cell. -/
theorem home_decs (hc : cells.ExactTo bound) (z : Int) (T : Int → Nat) (i o : List Nat)
    (k v : Nat) (hv : T z = v + k) (h : v + k ≤ bound) :
    Home cells (decsAt z k) (T, i, o) (update T z v, i, o) := by
  refine home_atCell (show BigStep cells _ ⟨z, T, i, o⟩ ⟨z, update T z v, i, o⟩ from ?_)
  induction k generalizing T with
  | zero => rw [← Nat.add_zero v, ← hv, Function.update_eq_self]; exact .nil _
  | succ k ih =>
      have hstep := bigStep_dec cells z T i o
      rw [hv, ← Nat.add_assoc, hc.decr_eq (v + k) (by omega)] at hstep
      have hrest := ih (update T z (v + k)) (Function.update_self _ _ _) (by omega)
      rw [Function.update_idem] at hrest
      exact bigStep_append (p := [.dec_val]) hstep hrest

/-- A loop that counts down. `S m` is what there is with `m` rounds to go. -/
theorem home_countLoop {z : Int} {body : Program} (S : Nat → (Int → Nat) × List Nat × List Nat)
    (h0 : (S 0).1 z = 0) :
    ∀ n, (∀ m < n, (S (m + 1)).1 z ≠ 0 ∧ Home cells body (S (m + 1)) (S m)) →
      Home cells (whileCell z body) (S n) (S 0)
  | 0, _ => home_while_zero h0
  | n + 1, h => home_while_step (h n (Nat.lt_succ_self n)).1 (h n (Nat.lt_succ_self n)).2
      (home_countLoop S h0 n fun m hm => h m (Nat.lt_succ_of_lt hm))

/-- The tape with the control cells from `0` on given as a list, those after
    it at zero, and a counter in unary on each side. -/
def panel (b : Int) (l : List Nat) (x y : Nat) : Int → Nat :=
  tapeOf b (row (fun _ => 0) 0 l) x y

section Panel

variable {b : Int} {l : List Nat} {x y : Nat} (i o : List Nat)

/-- Reading a control cell. -/
theorem panel_cell (n : Nat) (hn : n ≤ b) : panel b l x y n = l.getD n 0 := by
  unfold panel
  rw [tapeOf_control (by omega) hn]
  have h := row_apply (fun _ => 0) 0 l n
  rwa [Int.zero_add] at h

/-- Writing a control cell. -/
theorem panel_update {n : Nat} (hn : n < l.length) (hb : n ≤ b) (v : Nat) :
    update (panel b l x y) n v = panel b (l.set n v) x y := by
  unfold panel
  have h := update_row (fun _ => 0) 0 l hn v
  rw [Int.zero_add] at h
  rw [update_tapeOf (by omega) hb, h]

/-- The control cells after the list are at zero. -/
theorem row_end (h : l.length ≤ b) : row (fun _ => 0) 0 l b = 0 := by
  unfold row
  rw [if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

/-- The cell that says whether the right-hand counter is zero. -/
theorem panel_right : panel b l x y (b + 1) = if x = 0 then 0 else 1 := by
  unfold panel
  rw [tapeOf_right (by omega)]
  by_cases h : x = 0
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

/-- Adding a constant to a control cell. -/
theorem panel_incs (hc : cells.ExactTo bound) {n k : Nat} (v : Nat) (hn : n < l.length)
    (hb : n ≤ b) (hv : l.getD n 0 + k = v) (hle : v ≤ bound) :
    Home cells (incsAt n k) (panel b l x y, i, o) (panel b (l.set n v) x y, i, o) := by
  have h := home_incs hc n (panel b l x y) i o k (by rw [panel_cell n hb]; omega)
  rwa [panel_cell n hb, hv, panel_update hn hb] at h

/-- Subtracting a constant from a control cell. -/
theorem panel_decs (hc : cells.ExactTo bound) {n k : Nat} (v : Nat) (hn : n < l.length)
    (hb : n ≤ b) (hv : l.getD n 0 = v + k) (hle : v + k ≤ bound) :
    Home cells (decsAt n k) (panel b l x y, i, o) (panel b (l.set n v) x y, i, o) := by
  have h := home_decs hc n (panel b l x y) i o k v ((panel_cell n hb).trans hv) hle
  rwa [panel_update hn hb] at h

/-- Reading a character into a control cell. -/
theorem panel_read (hc : cells.ExactTo bound) {n : Nat} (hn : n < l.length) (hb : n ≤ b)
    (hle : i.headD 0 ≤ bound) :
    Home cells (atCell n [.read]) (panel b l x y, i, o)
      (panel b (l.set n (i.headD 0)) x y, i.tail, o) := by
  have h := home_read cells n (panel b l x y) i o
  rwa [hc.store_eq _ hle, panel_update hn hb] at h

end Panel

section Blocks

variable (hc : cells.ExactTo bound) (hbound : 60 ≤ bound) {b : Int} (hb : 6 ≤ b)

include hc hbound hb

/-- Doubling the right-hand counter `d` times adds `d` to its exponent. -/
theorem home_addExponent (s d w : Nat) (hd : d ≤ bound) (i o : List Nat) :
    Home cells (addExponent b) (panel b [0, 0, w, d, 0, 0] (2 ^ s) 0, i, o)
      (panel b [0, 0, w, 0, 0, 0] (2 ^ (s + d)) 0, i, o) := by
  have hbit := holdsBit_of_exactTo hc (by omega)
  have hloop := home_countLoop (cells := cells) (z := 3) (body := decsAt 3 1 ++ double b)
    (fun m => (panel b [0, 0, w, m, 0, 0] (2 ^ (s + (d - m))) 0, i, o))
    (panel_cell 3 (by omega)) d fun m hm => by
      refine ⟨fun h => Nat.succ_ne_zero m ((panel_cell 3 (by omega)).symm.trans h), ?_⟩
      have hend : row (fun _ => 0) 0 [0, 0, w, m, 0, 0] b = 0 :=
        row_end (show 6 ≤ b from hb)
      have hback := home_moveBack hbit (b := b) (ctl := row (fun _ => 0) 0 [0, 0, w, m, 0, 0])
        (by omega) hend rfl i o (0 + 2 * 2 ^ (s + (d - (m + 1)))) 0
      rw [show 0 + (0 + 2 * 2 ^ (s + (d - (m + 1)))) = 2 ^ (s + (d - m)) by
        rw [show s + (d - m) = s + (d - (m + 1)) + 1 by omega, Nat.pow_succ]; omega] at hback
      exact home_append (panel_decs (l := [0, 0, w, m + 1, 0, 0]) (n := 3) i o hc m
          (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega))
        (home_append (home_double hbit (by omega) hend rfl i o _ 0) hback)
  change Home cells _ (panel b [0, 0, w, d, 0, 0] (2 ^ (s + (d - d))) 0, i, o) _ at hloop
  rwa [Nat.sub_self, Nat.add_zero] at hloop

/-- One step of the count from `13`. -/
theorem home_countRound (e : Nat) (he : e < 13) (x y : Nat) (i o : List Nat) :
    Home cells countRound (panel b [0, 0, 0, e + 1, 0, 0] x y, i, o)
      (panel b [0, 0, 0, if e = 0 then 13 else e, 0, 0] x y, i, o) := by
  have h3 : ∀ e t f, panel b [0, 0, 0, e, t, f] x y 3 = e := fun _ _ _ => panel_cell 3 (by omega)
  have h4 : ∀ e t f, panel b [0, 0, 0, e, t, f] x y 4 = t := fun _ _ _ => panel_cell 4 (by omega)
  have h5 : ∀ e t f, panel b [0, 0, 0, e, t, f] x y 5 = f := fun _ _ _ => panel_cell 5 (by omega)
  refine home_append (panel_decs (l := [0, 0, 0, e + 1, 0, 0]) (n := 3) i o hc e
    (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega)) ?_
  refine home_append (panel_incs (l := [0, 0, 0, e, 0, 0]) (n := 5) i o hc 1
    (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega)) ?_
  change Home cells _ (panel b [0, 0, 0, e, 0, 1] x y, i, o) _
  have hclear := panel_decs (cells := cells) (b := b) (x := x) (y := y)
    (l := [0, 0, 0, e, 0, 1]) (n := 5) (k := 1) i o hc 0
    (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega)
  by_cases h0 : e = 0
  · subst h0
    rw [if_pos rfl]
    refine home_append (home_while_zero (h3 0 0 1)) <|
      home_append (home_while_once (b := (panel b [0, 0, 0, 13, 0, 0] x y, i, o)) ?_
        (home_append hclear (panel_incs (l := [0, 0, 0, 0, 0, 0]) (n := 3) i o hc 13
          (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega))) (h5 13 0 0))
        (home_while_zero (h4 13 0 0))
    exact fun h => Nat.one_ne_zero ((h5 0 0 1).symm.trans h)
  · rw [if_neg h0]
    have hout := home_countLoop (cells := cells) (z := 3) (body := decsAt 3 1 ++ incsAt 4 1)
      (fun m => (panel b [0, 0, 0, m, e - m, 0] x y, i, o)) (h3 _ _ _) e fun m hm =>
        ⟨fun h => Nat.succ_ne_zero m ((h3 _ _ _).symm.trans h),
          home_append (panel_decs (l := [0, 0, 0, m + 1, e - (m + 1), 0]) (n := 3) i o hc m
            (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega))
          (panel_incs (l := [0, 0, 0, m, e - (m + 1), 0]) (n := 4) i o hc (e - m)
            (Nat.lt_of_sub_eq_succ rfl) (by omega)
            (show e - (m + 1) + 1 = e - m by omega) (by omega))⟩
    have hback := home_countLoop (cells := cells) (z := 4) (body := decsAt 4 1 ++ incsAt 3 1)
      (fun m => (panel b [0, 0, 0, e - m, m, 0] x y, i, o)) (h4 _ _ _) e fun m hm =>
        ⟨fun h => Nat.succ_ne_zero m ((h4 _ _ _).symm.trans h),
          home_append (panel_decs (l := [0, 0, 0, e - (m + 1), m + 1, 0]) (n := 4) i o hc m
            (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega))
          (panel_incs (l := [0, 0, 0, e - (m + 1), m, 0]) (n := 3) i o hc (e - m)
            (Nat.lt_of_sub_eq_succ rfl) (by omega)
            (show e - (m + 1) + 1 = e - m by omega) (by omega))⟩
    change Home cells _ (panel b [0, 0, 0, e, e - e, 0] x y, i, o)
      (panel b [0, 0, 0, 0, e, 0] x y, i, o) at hout
    change Home cells _ (panel b [0, 0, 0, e - e, e, 0] x y, i, o)
      (panel b [0, 0, 0, e, 0, 0] x y, i, o) at hback
    rw [Nat.sub_self] at hout hback
    exact home_append (home_while_once (fun h => h0 ((h3 _ _ _).symm.trans h))
        (home_append hclear hout) (h3 _ _ _)) <|
      home_append (home_while_zero (h5 _ _ _)) hback

/-- Cell `3` is set to `13` less the right-hand counter modulo `13`, and the
    counter is left as it was. -/
theorem home_remainder (N : Nat) (i o : List Nat) :
    Home cells (remainder b) (panel b [0, 0, 0, 0, 0, 0] N 0, i, o)
      (panel b [0, 0, 0, 13 - N % 13, 0, 0] N 0, i, o) := by
  have hbit := holdsBit_of_exactTo hc (by omega)
  have hend : ∀ e, row (fun _ => 0) 0 [0, 0, 0, e, 0, 0] b = 0 := fun e =>
    row_end (show 6 ≤ b from hb)
  have hloop := home_countLoop (cells := cells) (z := b + 1)
    (body := decRight b ++ (incLeft ++ countRound))
    (fun m => (panel b [0, 0, 0, 13 - (N - m) % 13, 0, 0] m (N - m), i, o))
    (panel_right.trans (if_pos rfl)) N fun m hm => by
      refine ⟨fun h => ?_, ?_⟩
      · exact Nat.one_ne_zero ((if_neg (Nat.succ_ne_zero m)).symm.trans
          (panel_right.symm.trans h))
      · have hround := home_countRound hc hbound hb (12 - (N - (m + 1)) % 13) (by omega) m
          (N - (m + 1) + 1) i o
        rw [show 12 - (N - (m + 1)) % 13 + 1 = 13 - (N - (m + 1)) % 13 by omega,
          show (if 12 - (N - (m + 1)) % 13 = 0 then 13 else 12 - (N - (m + 1)) % 13) =
            13 - (N - m) % 13 by split_ifs <;> omega] at hround
        have hall := home_append (home_decRight hbit (by omega) (hend _) i o)
          (home_append (home_incLeft hbit (by omega) rfl i o) hround)
        rwa [show N - (m + 1) + 1 = N - m by omega] at hall
  change Home cells _ (panel b [0, 0, 0, 13 - (N - N) % 13, 0, 0] N (N - N), i, o)
    (panel b [0, 0, 0, 13 - N % 13, 0, 0] 0 N, i, o) at hloop
  rw [Nat.sub_self] at hloop
  have hback := home_moveBack hbit (b := b)
    (ctl := row (fun _ => 0) 0 [0, 0, 0, 13 - N % 13, 0, 0]) (by omega) (hend _) rfl i o N 0
  rw [Nat.zero_add] at hback
  exact home_append (panel_incs (l := [0, 0, 0, 0, 0, 0]) (n := 3) i o hc 13
    (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega)) (home_append hloop hback)

/-- Writing the character numbered `59` less cell `3`. -/
theorem home_writeChar (e : Nat) (he : e ≤ 59) (x y : Nat) (i o : List Nat) :
    Home cells writeChar (panel b [0, 0, 0, e, 0, 0] x y, i, o)
      (panel b [0, 0, 0, 0, 0, 0] x y, i, (59 - e) :: o) := by
  have hdown := home_countLoop (cells := cells) (z := 3) (body := decsAt 3 1 ++ decsAt 4 1)
    (fun m => (panel b [0, 0, 0, m, 59 - e + m, 0] x y, i, o)) (panel_cell 3 (by omega)) e
    fun m hm => ⟨fun h => Nat.succ_ne_zero m ((panel_cell 3 (by omega)).symm.trans h),
      home_append (panel_decs (l := [0, 0, 0, m + 1, 59 - e + (m + 1), 0]) (n := 3) i o hc m
        (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega))
      (panel_decs (l := [0, 0, 0, m, 59 - e + (m + 1), 0]) (n := 4) i o hc (59 - e + m)
        (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega))⟩
  change Home cells _ (panel b [0, 0, 0, e, 59 - e + e, 0] x y, i, o)
    (panel b [0, 0, 0, 0, 59 - e, 0] x y, i, o) at hdown
  rw [show 59 - e + e = 59 by omega] at hdown
  have hwrite : Home cells (atCell 4 [.write]) (panel b [0, 0, 0, 0, 59 - e, 0] x y, i, o)
      (panel b [0, 0, 0, 0, 59 - e, 0] x y, i, (59 - e) :: o) := by
    refine home_atCell (.cmd (congrArg some ?_) (.nil _))
    exact State.ext rfl rfl rfl (congrArg (· :: o)
      (panel_cell (l := [0, 0, 0, 0, 59 - e, 0]) 4 (by omega)))
  have hclear := home_countLoop (cells := cells) (z := 4) (body := decsAt 4 1)
    (fun m => (panel b [0, 0, 0, 0, m, 0] x y, i, (59 - e) :: o)) (panel_cell 4 (by omega))
    (59 - e) fun m hm => ⟨fun h => Nat.succ_ne_zero m ((panel_cell 4 (by omega)).symm.trans h),
      panel_decs (l := [0, 0, 0, 0, m + 1, 0]) (n := 4) i _ hc m
        (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega)⟩
  exact home_append (panel_incs (l := [0, 0, 0, e, 0, 0]) (n := 4) i o hc 59
    (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega))
    (home_append hdown (home_append hwrite hclear))

end Blocks

/-- The program `c` computes `stepFun f` on exponents, and leaves the control
    cells at zero. -/
def Calls (cells : Cells) (b : Int) (f : Nat →. Nat) (c : Program) : Prop :=
  ∀ s x, x ∈ stepFun f s → ∀ i o, Home cells c
    (panel b [0, 0, 0, 0, 0, 0] (2 ^ s) 0, i, o) (panel b [0, 0, 0, 0, 0, 0] (2 ^ x) 0, i, o)

section Loops

variable (hc : cells.ExactTo bound) (hbound : 60 ≤ bound) {b : Int} (hb : 6 ≤ b)
  {f : Nat →. Nat} {c : Program} (hcall : Calls cells b f c)

include hc hbound hb hcall

/-- Reading the rest of a number, when a call would leave `40` times what has
    been read already. -/
theorem home_readDigits {rest : List Nat} (hrest : rest = [] ∨ ∃ r, rest = 10 :: r)
    (o : List Nat) : ∀ (ds : List Nat) (v s : Nat), 40 * v ∈ stepFun f s → (∀ d ∈ ds, d < 10) →
    Home cells (whileCell 2 (decsAt 2 1 ++ (c ++ (atCell 3 [.read] ++
        whileCell 3 (decsAt 3 10 ++
          whileCell 3 (decsAt 3 38 ++ (addExponent b ++ incsAt 2 1)))))))
      (panel b [0, 0, 1, 0, 0, 0] (2 ^ s) 0, ds.map (· + 48) ++ rest, o)
      (panel b [0, 0, 0, 0, 0, 0] (2 ^ (40 * decimalValue v ds)) 0, rest.tail, o) := by
  have h2 : ∀ w e x, panel b [0, 0, w, e, 0, 0] x 0 2 = w := fun _ _ _ => panel_cell 2 (by omega)
  have h3 : ∀ w e x, panel b [0, 0, w, e, 0, 0] x 0 3 = e := fun _ _ _ => panel_cell 3 (by omega)
  have hne : ∀ x, panel b [0, 0, 1, 0, 0, 0] x 0 2 ≠ 0 := fun x h =>
    Nat.one_ne_zero ((h2 1 0 x).symm.trans h)
  have hflag := fun x i => panel_decs (cells := cells) (b := b) (x := x) (y := 0)
    (l := [0, 0, 1, 0, 0, 0]) (n := 2) (k := 1) i o hc 0
    (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega)
  have hread := fun x i hle => panel_read (cells := cells) (b := b) (x := x) (y := 0)
    (l := [0, 0, 0, 0, 0, 0]) (n := 3) i o hc (Nat.lt_of_sub_eq_succ rfl) (by omega) hle
  have hten := fun x e i (he : e + 10 ≤ bound) => panel_decs (cells := cells) (b := b) (x := x)
    (y := 0) (l := [0, 0, 0, e + 10, 0, 0]) (n := 3) (k := 10) i o hc e
    (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl he
  intro ds
  induction ds with
  | nil =>
      intro v s hs _
      refine home_while_once (hne _) (home_append (hflag _ _) (home_append (hcall _ _ hs _ _) ?_))
        (h2 0 0 _)
      rcases hrest with rfl | ⟨r, rfl⟩
      · exact home_append (hread _ [] (Nat.zero_le _)) (home_while_zero (h3 0 0 _))
      · exact home_append (hread _ (10 :: r) (show 10 ≤ bound by omega))
          (home_while_once (fun h => Nat.succ_ne_zero 9 ((h3 0 10 _).symm.trans h))
            (home_append (hten _ 0 r (by omega)) (home_while_zero (h3 0 0 _))) (h3 0 0 _))
  | cons d ds ih =>
      intro v s hs hds
      have hd : d < 10 := hds d List.mem_cons_self
      refine home_while_step (hne _) (home_append (hflag _ _) (home_append (hcall _ _ hs _ _)
        (home_append (hread _ ((d + 48) :: (ds.map (· + 48) ++ rest))
            (show d + 48 ≤ bound by omega)) (home_while_once
          (b := (panel b [0, 0, 1, 0, 0, 0] (2 ^ (40 * v + d)) 0, ds.map (· + 48) ++ rest, o))
          (fun h => Nat.succ_ne_zero (d + 47) ((h3 0 (d + 48) _).symm.trans h))
          (home_append (hten _ (d + 38) _ (by omega)) (home_while_once
            (fun h => Nat.succ_ne_zero (d + 37) ((h3 0 (d + 38) _).symm.trans h))
            (home_append (panel_decs (l := [0, 0, 0, d + 38, 0, 0]) (n := 3) (k := 38) _ o hc d
                (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega))
              (home_append (home_addExponent hc hbound hb (40 * v) d 0 (by omega) _ o)
                (panel_incs (l := [0, 0, 0, 0, 0, 0]) (n := 2) _ o hc 1
                  (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega)))) (h3 1 0 _)))
          (h3 1 0 _))))) ?_
      exact ih (10 * v + d) (40 * v + d) (stepFun_read f v hd)
        fun x hx => hds x (List.mem_cons_of_mem d hx)

/-- Writing the digits packed into the exponent. -/
theorem home_writeDigits (i : List Nat) (ds : List Nat) : (∀ d ∈ ds, d < 10) → ∀ o,
    Home cells (whileCell 2 (decsAt 2 1 ++ (remainder b ++ (decsAt 3 1 ++
        whileCell 3 (writeChar ++ (c ++ incsAt 2 1))))))
      (panel b [0, 0, 1, 0, 0, 0] (2 ^ showState (packDigits ds)) 0, i, o)
      (panel b [0, 0, 0, 0, 0, 0] (2 ^ showState 0) 0, i, ds.map (· + 48) ++ o) := by
  have h2 : ∀ w e x, panel b [0, 0, w, e, 0, 0] x 0 2 = w := fun _ _ _ => panel_cell 2 (by omega)
  have h3 : ∀ w e x, panel b [0, 0, w, e, 0, 0] x 0 3 = e := fun _ _ _ => panel_cell 3 (by omega)
  have hne : ∀ x, panel b [0, 0, 1, 0, 0, 0] x 0 2 ≠ 0 := fun x h =>
    Nat.one_ne_zero ((h2 1 0 x).symm.trans h)
  have hflag := fun x o => panel_decs (cells := cells) (b := b) (x := x) (y := 0)
    (l := [0, 0, 1, 0, 0, 0]) (n := 2) (k := 1) i o hc 0
    (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega)
  have hless := fun x e o (he : e + 1 ≤ bound) => panel_decs (cells := cells) (b := b) (x := x)
    (y := 0) (l := [0, 0, 0, e + 1, 0, 0]) (n := 3) (k := 1) i o hc e
    (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl he
  induction ds using List.reverseRecOn with
  | nil =>
      intro _ o
      have hrem := home_remainder hc hbound hb (2 ^ showState 0) i o
      rw [showState_mod, if_pos rfl] at hrem
      exact home_while_once (hne _) (home_append (hflag _ o) (home_append hrem
        (home_append (hless _ 0 o (by omega)) (home_while_zero (h3 0 0 _))))) (h2 0 0 _)
  | append_singleton ds d ih =>
      intro hds o
      have hd : d < 10 := hds d (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      have hrem := home_remainder hc hbound hb (2 ^ showState (packDigits (ds ++ [d]))) i o
      have hnext := stepFun_show f (packDigits (ds ++ [d]))
      rw [packDigits_append] at hrem hnext ⊢
      rw [showState_mod, show (11 * packDigits ds + (d + 1)) % 11 = d + 1 by omega,
        if_neg (Nat.succ_ne_zero d), show 13 - (d + 1) = 11 - d + 1 by omega] at hrem
      rw [show (11 * packDigits ds + (d + 1)) / 11 = packDigits ds by omega] at hnext
      have hchar := home_writeChar hc hbound hb (11 - d) (by omega)
        (2 ^ showState (11 * packDigits ds + (d + 1))) 0 i o
      rw [show 59 - (11 - d) = d + 48 by omega] at hchar
      rw [List.map_append, List.append_assoc]
      refine home_while_step (hne _) (home_append (hflag _ o) (home_append hrem
        (home_append (hless _ (11 - d) o (by omega)) (home_while_once
          (fun h => absurd ((h3 0 (11 - d) _).symm.trans h) (by omega))
          (home_append hchar (home_append (hcall _ _ hnext i _)
            (panel_incs (l := [0, 0, 0, 0, 0, 0]) (n := 2) i _ hc 1
              (Nat.lt_of_sub_eq_succ rfl) (by omega) rfl (by omega)))) (h3 1 0 _)))))
        (ih (fun x hx => hds x (List.mem_append_left _ hx)) ((d + 48) :: o))

end Loops

end Unary

end LeanBF
