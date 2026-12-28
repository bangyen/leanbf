/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.PackedCompiler
import LeanBF.Theory.FiveCells
import LeanBF.Theory.Loader
import LeanBF.Theory.Packing.Support
import LeanBF.Theory.Unary.InputOutput
import LeanBF.Theory.Universal.Machine

/-!
# Three Cells Are Enough

`Packed.program` follows a register machine both ways and stays in cells `0` to
`2`, so every partial recursive function has a program that uses three cells
(`packed_computes`).

A pass of the main loop does one of two things. While the state is at least the
modulus, it subtracts the modulus and adds one to the quotient. Otherwise it
takes one step of the machine. `Split` holds through both, so a run of the loop
is read off pass by pass, and nothing has to count the passes.

The tapes are written with `Small.five`, which takes a list of any length.

## Main definitions

* `primes`: The product of the first primes.
* `Split`: The state, divided part way.

## Theorems

* `home_multiply`: Multiplying the quotient out.
* `home_undo`: Dividing to get it back.
* `home_out`: Moving a multiple of cell `0` to cell `1`.
* `home_back`: Moving cell `1` to cell `0`.
* `home_half`: Moving half of cell `0` to cell `1`.
* `home_dispatch`: Running the case for the remainder.
* `home_dispatch_past`: Dividing once.
* `home_pass`: A pass that runs a case.
* `home_pass_past`: A pass that divides.
* `home_while_induct`: Reading a run of a loop backwards.
* `split_div`: What the remainder says about the state.
* `cases_get`: The case for a remainder.
* `split_next`: A state that has not been divided yet.
* `dvd_primes`: Each prime divides their product.
* `cases_pos`: Every case can be undone.
* `home_step`: A pass that takes a step.
* `home_stop`: The last pass.
* `cases_length`: The number of cases.
* `home_past`: A pass that divides keeps the state.
* `home_divide`: Dividing until a case runs.
* `home_compile`: The loop follows the machine.
* `runsTo_of_compile`: If the loop halts, so does the machine.
* `home_load`: The loader.
* `home_print`: The printer.
* `frame_dispatch`: The dispatch stays in three cells.
* `frame_program`: So does the whole program.
* `packed_computes`: Three cells compute every partial recursive function.
-/

namespace LeanBF

namespace Packed

open Unary (Home home_append home_while_zero home_while_step home_while_once home_countLoop
  home_read home_atCell incsAt decsAt whileCell atCell)
open Small (five five_cell five_zero five_ne five_incs five_decs frame_whileCell frame_incsAt
  frame_decsAt frame_atCell)
open Register (packRange)

section Blocks

variable (i o : List Nat)

/-- Multiplying the quotient out into cell `1`. -/
theorem home_multiply (a v y q : Nat) :
    Home .unbounded (whileCell 2 (decsAt 2 1 ++ incsAt 1 a)) (five [v, y, q], i, o)
      (five [v, y + a * q, 0], i, o) := by
  have h := home_countLoop (cells := .unbounded) (z := 2)
    (body := decsAt 2 1 ++ incsAt 1 a)
    (fun m => (five [v, y + a * (q - m), m], i, o)) (five_zero 2 rfl) q fun m hm =>
      ⟨five_ne 2 rfl,
        home_append (five_decs (l := [v, y + a * (q - (m + 1)), m + 1]) (n := 2) i o m
          (Nat.lt_of_sub_eq_succ rfl) rfl)
        (five_incs (l := [v, y + a * (q - (m + 1)), m]) (n := 1) i o (y + a * (q - m))
          (Nat.lt_of_sub_eq_succ rfl) (by
            change y + a * (q - (m + 1)) + a = y + a * (q - m)
            rw [Nat.add_assoc, ← Nat.mul_succ, show (q - (m + 1)).succ = q - m by omega]))⟩
  change Home _ _ (five [v, y + a * (q - q), q], i, o) (five [v, y + a * q, 0], i, o) at h
  rwa [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at h

/-- Dividing to get the quotient back. -/
theorem home_undo {a : Nat} (ha : 0 < a) (v c q : Nat) :
    Home .unbounded (whileCell 1 (decsAt 1 a ++ incsAt 2 1)) (five [v, a * q, c], i, o)
      (five [v, 0, c + q], i, o) := by
  have h := home_countLoop (cells := .unbounded) (z := 1) (body := decsAt 1 a ++ incsAt 2 1)
    (fun m => (five [v, a * m, c + (q - m)], i, o)) (five_zero 1 rfl) q fun m hm =>
      ⟨five_ne (k := a * (m + 1) - 1) 1 (Nat.sub_add_cancel (Nat.mul_pos ha (Nat.succ_pos m))).symm,
        home_append (five_decs (l := [v, a * (m + 1), c + (q - (m + 1))]) (n := 1) i o (a * m)
          (Nat.lt_of_sub_eq_succ rfl) rfl)
        (five_incs (l := [v, a * m, c + (q - (m + 1))]) (n := 2) i o (c + (q - m))
          (Nat.lt_of_sub_eq_succ rfl) (show c + (q - (m + 1)) + 1 = c + (q - m) by omega))⟩
  change Home _ _ (five [v, a * q, c + (q - q)], i, o) (five [v, 0, c + q], i, o) at h
  rwa [Nat.sub_self] at h

/-- Moving a multiple of cell `0` to cell `1`. -/
theorem home_out (a x y c : Nat) :
    Home .unbounded (whileCell 0 (decsAt 0 1 ++ incsAt 1 a)) (five [x, y, c], i, o)
      (five [0, y + a * x, c], i, o) := by
  have h := home_countLoop (cells := .unbounded) (z := 0)
    (body := decsAt 0 1 ++ incsAt 1 a)
    (fun m => (five [m, y + a * (x - m), c], i, o)) (five_zero 0 rfl) x fun m hm =>
      ⟨five_ne 0 rfl,
        home_append (five_decs (l := [m + 1, y + a * (x - (m + 1)), c]) (n := 0) i o m
          (Nat.lt_of_sub_eq_succ rfl) rfl)
        (five_incs (l := [m, y + a * (x - (m + 1)), c]) (n := 1) i o (y + a * (x - m))
          (Nat.lt_of_sub_eq_succ rfl) (by
            change y + a * (x - (m + 1)) + a = y + a * (x - m)
            rw [Nat.add_assoc, ← Nat.mul_succ, show (x - (m + 1)).succ = x - m by omega]))⟩
  change Home _ _ (five [x, y + a * (x - x), c], i, o) (five [0, y + a * x, c], i, o) at h
  rwa [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at h

/-- Moving cell `1` to cell `0`. -/
theorem home_back (x y c : Nat) :
    Home .unbounded (whileCell 1 (decsAt 1 1 ++ incsAt 0 1)) (five [x, y, c], i, o)
      (five [x + y, 0, c], i, o) := by
  have h := home_countLoop (cells := .unbounded) (z := 1)
    (body := decsAt 1 1 ++ incsAt 0 1)
    (fun m => (five [x + (y - m), m, c], i, o)) (five_zero 1 rfl) y fun m hm =>
      ⟨five_ne 1 rfl,
        home_append (five_decs (l := [x + (y - (m + 1)), m + 1, c]) (n := 1) i o m
          (Nat.lt_of_sub_eq_succ rfl) rfl)
        (five_incs (l := [x + (y - (m + 1)), m, c]) (n := 0) i o (x + (y - m))
          (Nat.lt_of_sub_eq_succ rfl) (show x + (y - (m + 1)) + 1 = x + (y - m) by omega))⟩
  change Home _ _ (five [x + (y - y), y, c], i, o) (five [x + y, 0, c], i, o) at h
  rwa [Nat.sub_self, Nat.add_zero] at h

/-- Moving half of cell `0` to cell `1`. -/
theorem home_half (x c : Nat) :
    Home .unbounded (whileCell 0 (decsAt 0 2 ++ incsAt 1 1)) (five [2 * x, 0, c], i, o)
      (five [0, x, c], i, o) := by
  have h := home_countLoop (cells := .unbounded) (z := 0)
    (body := decsAt 0 2 ++ incsAt 1 1)
    (fun m => (five [2 * m, x - m, c], i, o)) (five_zero 0 rfl) x fun m hm =>
      ⟨five_ne (k := 2 * m + 1) 0 rfl,
        home_append (five_decs (l := [2 * (m + 1), x - (m + 1), c]) (n := 0) i o (2 * m)
          (Nat.lt_of_sub_eq_succ rfl) rfl)
        (five_incs (l := [2 * m, x - (m + 1), c]) (n := 1) i o (x - m)
          (Nat.lt_of_sub_eq_succ rfl) (show x - (m + 1) + 1 = x - m by omega))⟩
  change Home _ _ (five [2 * x, x - x, c], i, o) (five [0, x, c], i, o) at h
  rwa [Nat.sub_self] at h

/-- Cell `0` counts down to its case, which is worked out at every depth and
    undone at all but the last. -/
theorem home_dispatch {q a b c : Nat} : ∀ (table : List (Nat × Nat × Nat)) (v : Nat),
    (∀ e ∈ table, 0 < e.1) → table[v]? = some (a, b, c) →
      Home .unbounded (dispatch table) (five [v, 0, q], i, o) (five [0, a * q + b, c], i, o)
  | [], _, _, h => by cases h
  | (a', b', c') :: rest, v, hpos, h => by
      have hmul := home_multiply i o a' v 0 q
      rw [Nat.zero_add] at hmul
      refine home_append hmul (home_append
        (five_incs (l := [v, a' * q, 0]) (n := 2) i o c' (Nat.lt_of_sub_eq_succ rfl)
          (Nat.zero_add _)) (home_append
        (five_incs (l := [v, a' * q, c']) (n := 1) i o (a' * q + b')
          (Nat.lt_of_sub_eq_succ rfl) rfl) ?_))
      cases v with
      | zero =>
          cases h
          exact home_while_zero (five_zero 0 rfl)
      | succ v =>
          have hundo := home_undo i o (hpos _ List.mem_cons_self) v c' q
          exact home_while_once (five_ne 0 rfl) (home_append
            (five_decs (l := [v + 1, a' * q + b', c']) (n := 0) i o v (Nat.succ_pos 2) rfl)
            (home_append (five_decs (l := [v, a' * q + b', c']) (n := 1) i o (a' * q)
              (Nat.lt_of_sub_eq_succ rfl) rfl) (home_append hundo (home_append
            (five_decs (l := [v, 0, c' + q]) (n := 2) i o q (Nat.lt_of_sub_eq_succ rfl)
              (Nat.add_comm _ _))
            (home_dispatch rest v (fun e he => hpos e (List.mem_cons_of_mem _ he)) h)))))
            (five_zero 0 rfl)

/-- Past the last case, count the division. -/
theorem home_dispatch_past (q : Nat) : ∀ (table : List (Nat × Nat × Nat)) (e : Nat),
    (∀ e ∈ table, 0 < e.1) →
    Home .unbounded (dispatch table) (five [table.length + e, 0, q], i, o)
      (five [0, e, q + 2], i, o)
  | [], e, _ => by
      have h := home_out i o 1 e 0 (q + 2)
      rw [Nat.zero_add, Nat.one_mul] at h
      rw [List.length_nil, Nat.zero_add]
      exact home_append (five_incs (l := [e, 0, q]) (n := 2) i o (q + 2)
        (Nat.lt_of_sub_eq_succ rfl) rfl) h
  | (a, b, c) :: rest, e, hpos => by
      rw [List.length_cons, show rest.length + 1 + e = rest.length + e + 1 by omega]
      have hmul := home_multiply i o a (rest.length + e + 1) 0 q
      rw [Nat.zero_add] at hmul
      have hundo := home_undo i o (hpos _ List.mem_cons_self) (rest.length + e) c q
      exact home_append hmul (home_append
        (five_incs (l := [rest.length + e + 1, a * q, 0]) (n := 2) i o c
          (Nat.lt_of_sub_eq_succ rfl) (Nat.zero_add _)) (home_append
        (five_incs (l := [rest.length + e + 1, a * q, c]) (n := 1) i o (a * q + b)
          (Nat.lt_of_sub_eq_succ rfl) rfl)
        (home_while_once (five_ne 0 rfl) (home_append
          (five_decs (l := [rest.length + e + 1, a * q + b, c]) (n := 0) i o (rest.length + e)
            (Nat.succ_pos 2) rfl) (home_append
          (five_decs (l := [rest.length + e, a * q + b, c]) (n := 1) i o (a * q)
            (Nat.lt_of_sub_eq_succ rfl) rfl) (home_append hundo (home_append
          (five_decs (l := [rest.length + e, 0, c + q]) (n := 2) i o q
            (Nat.lt_of_sub_eq_succ rfl) (Nat.add_comm _ _))
          (home_dispatch_past q rest e fun e he => hpos e (List.mem_cons_of_mem _ he))))))
          (five_zero 0 rfl))))

/-- A pass that runs a case. -/
theorem home_pass {table : List (Nat × Nat × Nat)} {v q a b c : Nat}
    (hpos : ∀ e ∈ table, 0 < e.1) (h : table[v]? = some (a, b, c)) :
    Home .unbounded (pass table) (five [v, 0, q + 1], i, o) (five [a * q + b, 0, c], i, o) := by
  have hback := home_back i o 0 (a * q + b) c
  rw [Nat.zero_add] at hback
  exact home_append (five_decs (l := [v, 0, q + 1]) (n := 2) i o q (Nat.lt_of_sub_eq_succ rfl) rfl)
    (home_append (home_dispatch i o table v hpos h) hback)

/-- A pass that divides. -/
theorem home_pass_past (table : List (Nat × Nat × Nat)) (hpos : ∀ e ∈ table, 0 < e.1) (q e : Nat) :
    Home .unbounded (pass table) (five [table.length + e, 0, q + 1], i, o)
      (five [e, 0, q + 2], i, o) := by
  have hback := home_back i o 0 e (q + 2)
  rw [Nat.zero_add] at hback
  exact home_append (five_decs (l := [table.length + e, 0, q + 1]) (n := 2) i o q
    (Nat.lt_of_sub_eq_succ rfl) rfl) (home_append (home_dispatch_past i o q table e hpos) hback)

end Blocks

/-- Reading a run of a loop backwards. To show `P` of where a halting loop
    starts, it is enough to show it from `P` of where one pass leads. -/
theorem home_while_induct {cells : Cells} {z : Int} {body : Program}
    {P : (Int → Nat) × List Nat × List Nat → Prop}
    (hP : ∀ a, (a.1 z ≠ 0 → ∀ b, Home cells body a b → P b) → P a)
    {a : (Int → Nat) × List Nat × List Nat} {t : State}
    (h : BigStep cells (whileCell z body) ⟨0, a.1, a.2.1, a.2.2⟩ t) : P a := by
  rcases bigStep_append_inv h _ _ rfl with ⟨v, hv, -⟩
  rcases bigStep_append_inv hv _ _ rfl with ⟨w, hw, hloop⟩
  cases bigStep_deterministic hw (bigStep_movePtr cells 0 z _ _ _)
  generalize hprog : [Instruction.loop (Compiler.movePtr z 0 ++ body ++
    Compiler.movePtr 0 z)] = prog at hloop
  generalize hst : (⟨z, a.1, a.2.1, a.2.2⟩ : State) = st at hloop
  clear h hv hw
  induction hloop generalizing a with
  | nil => cases hprog
  | cmd heff => cases hprog; cases heff
  | skip h0 =>
      subst hst
      exact hP a fun hne => absurd h0 hne
  | again h0 hbody _ _ ih =>
      cases hprog
      subst hst
      refine hP a fun _ b hb => ?_
      have hpass := bigStep_append (bigStep_append (bigStep_movePtr cells z 0 _ _ _) hb)
        (bigStep_movePtr cells 0 z _ _ _)
      cases bigStep_deterministic hbody hpass
      exact ih rfl rfl

section Machine

variable (p : Register.Program) (R : Nat)

/-- The product of the first `R` primes. -/
noncomputable def primes (R : Nat) : Nat := packRange (fun _ => 1) R

/-- The tape while the machine is in state `s`: cell `0` holds the state, less
    some multiples of the modulus that cell `2` has counted. -/
def Split (s : Register.State) (v q : Nat) : Prop :=
  v + (p.length + 1) * primes R * q
    = (p.length + 1) * packRange s.regs R + min s.pc p.length

variable {p R} {s s' : Register.State} {v q : Nat}

/-- The remainder gives the program counter, and the packed registers modulo the
    product of the primes. -/
theorem split_div (h : Split p R s v q) :
    v % (p.length + 1) = min s.pc p.length ∧
      primes R * q + v / (p.length + 1) = packRange s.regs R := by
  have hlt : min s.pc p.length < p.length + 1 := by omega
  have hpos : 0 < p.length + 1 := Nat.succ_pos _
  unfold Split at h
  rw [Nat.mul_assoc] at h
  have hmod := congrArg (· % (p.length + 1)) h
  have hdiv := congrArg (· / (p.length + 1)) h
  dsimp only at hmod hdiv
  rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at hmod
  rw [Nat.add_mul_div_left _ _ hpos, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt] at hdiv
  exact ⟨hmod, by omega⟩

/-- The case for a remainder. -/
theorem cases_get (h : Split p R s v q) (hv : v < (p.length + 1) * primes R) :
    (cases regPrime (primes R) p)[v]? = some (action regPrime (primes R) p.length
      (v / (p.length + 1)) (p : List Register.Instruction)[s.pc]?) := by
  unfold cases
  rw [List.getElem?_map, List.getElem?_range hv, Option.map_some, (split_div h).1]
  congr 2
  rcases Nat.lt_or_ge s.pc p.length with hlt | hge
  · rw [Nat.min_eq_left (Nat.le_of_lt hlt)]
  · rw [Nat.min_eq_right hge, List.getElem?_eq_none (Nat.le_refl _), List.getElem?_eq_none hge]

/-- A state that has not been divided yet. -/
theorem split_next (s : Register.State) :
    Split p R s ((p.length + 1) * packRange s.regs R + min s.pc p.length) 0 := by
  unfold Split
  rw [Nat.mul_zero, Nat.add_zero]

/-- A register's prime divides the product of the primes. -/
theorem dvd_primes {r : Nat} (hr : r < R) : regPrime r ∣ primes R := by
  have h := Register.packRange_setReg_succ (fun _ => 1) R r hr 0
  have he : (fun i => if i = r then 0 + 1 else 1) = fun _ : Nat => 1 :=
    funext fun i => by split_ifs <;> rfl
  rw [he] at h
  exact ⟨_, h⟩

/-- Every case multiplies by something, so it can be undone. -/
theorem cases_pos (hm : Register.MentionsBelow p R) :
    ∀ e ∈ cases regPrime (primes R) p, 0 < e.1 := by
  intro e he
  have hP : 0 < primes R := Register.packRange_pos _ _
  rcases List.mem_map.mp he with ⟨v, _, rfl⟩
  cases hget : (p : List Register.Instruction)[v % (p.length + 1)]? with
  | none => exact hP
  | some instr =>
      cases instr with
      | halt => exact hP
      | inc r _ => exact Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (regPrime_prime r).pos hP)
      | jzdec r _ _ =>
          rcases List.getElem?_eq_some_iff.mp hget with ⟨hlt, hinstr⟩
          have hr := hm _ hlt
          rw [hinstr] at hr
          dsimp only [action]
          split_ifs
          · exact Nat.mul_pos (Nat.succ_pos _)
              (Nat.div_pos (Nat.le_of_dvd hP (dvd_primes hr)) (regPrime_prime r).pos)
          · exact Nat.mul_pos (Nat.succ_pos _) hP

/-- A pass that takes a step. -/
theorem home_step (hm : Register.MentionsBelow p R) (h : Split p R s v q)
    (hv : v < (p.length + 1) * primes R) (hstep : Register.step p s = some s') (i o : List Nat) :
    Home .unbounded (pass (cases regPrime (primes R) p)) (five [v, 0, q + 1], i, o)
      (five [(p.length + 1) * packRange s'.regs R + min s'.pc p.length, 0, 1], i, o) := by
  have hg := (split_div h).2
  have hcase := cases_get h hv
  generalize v / (p.length + 1) = d at hg hcase
  unfold Register.step at hstep
  cases hget : (p : List Register.Instruction)[s.pc]? with
  | none => rw [hget] at hstep; cases hstep
  | some instr =>
      rw [hget] at hstep hcase
      rcases List.getElem?_eq_some_iff.mp hget with ⟨hlt, hinstr⟩
      have hmen := hm s.pc hlt
      rw [hinstr] at hmen
      cases instr with
      | halt => cases hstep
      | inc r next =>
          cases hstep
          have hpack : packRange (Register.setReg s r (s.regs r + 1)).regs R
              = regPrime r * packRange s.regs R := by
            refine (Register.packRange_setReg_succ s.regs R r hmen (s.regs r)).trans ?_
            congr 2
            funext j
            split_ifs with hj
            · rw [hj]
            · rfl
          have hrun := home_pass i o (q := q) (cases_pos hm) hcase
          rw [show (p.length + 1) * (regPrime r * primes R) * q +
              ((p.length + 1) * (regPrime r * d) + min next p.length)
              = (p.length + 1) * (regPrime r * (primes R * q + d)) + min next p.length
              by ring, hg, ← hpack] at hrun
          exact hrun
      | jzdec r z n =>
          have hpr : 0 < regPrime r := (regPrime_prime r).pos
          rcases dvd_primes hmen with ⟨P', hP'⟩
          by_cases hr0 : s.regs r = 0
          · dsimp only at hstep
            rw [if_pos hr0] at hstep
            cases hstep
            have hne : ¬ d % regPrime r = 0 := fun hd => by
              refine (unpack_eq_zero_iff regPrime r _ (Register.packRange_pos s.regs R)
                regPrime_prime).mp ((Register.unpack_packRange s.regs R r hmen).trans hr0) ?_
              rw [← hg, hP', Nat.mul_assoc]
              exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_of_mod_eq_zero hd)
            simp only [action, if_neg hne] at hcase
            have hrun := home_pass i o (q := q) (cases_pos hm) hcase
            rw [show (p.length + 1) * primes R * q + ((p.length + 1) * d + min z p.length)
                = (p.length + 1) * (primes R * q + d) + min z p.length by ring, hg] at hrun
            exact hrun
          · dsimp only at hstep
            rw [if_neg hr0] at hstep
            cases hstep
            have hpred := Register.packRange_setReg_pred s.regs R r hmen (Nat.pos_of_ne_zero hr0)
            have hd : regPrime r ∣ d := by
              have hdvd : regPrime r ∣ primes R * q := by
                rw [hP', Nat.mul_assoc]
                exact Nat.dvd_mul_right _ _
              exact (Nat.dvd_add_right hdvd).mp (hg ▸ ⟨_, hpred⟩)
            rcases hd with ⟨d', rfl⟩
            simp only [action, if_pos (Nat.mul_mod_right _ _),
              Nat.mul_div_cancel_left _ hpr] at hcase
            have hdiv : primes R / regPrime r = P' := by rw [hP', Nat.mul_div_cancel_left _ hpr]
            rw [hdiv] at hcase
            have hnew : P' * q + d'
                = packRange (Register.setReg s r (s.regs r - 1)).regs R := by
              refine Nat.eq_of_mul_eq_mul_left hpr (Eq.trans ?_ hpred)
              rw [← hg, hP']
              ring
            have hrun := home_pass i o (q := q) (cases_pos hm) hcase
            rw [show (p.length + 1) * P' * q + ((p.length + 1) * d' + min n p.length)
                = (p.length + 1) * (P' * q + d') + min n p.length by ring, hnew] at hrun
            exact hrun

/-- The last pass leaves the packed registers in cell `0`. -/
theorem home_stop (hm : Register.MentionsBelow p R)
    (h : Split p R s v q) (hv : v < (p.length + 1) * primes R)
    (hstop : (p : List Register.Instruction)[s.pc]? = some .halt ∨
      (p : List Register.Instruction)[s.pc]? = none) (i o : List Nat) :
    Home .unbounded (pass (cases regPrime (primes R) p)) (five [v, 0, q + 1], i, o)
      (five [packRange s.regs R, 0, 0], i, o) := by
  have hcase := cases_get h hv
  rw [← (split_div h).2]
  rcases hstop with hget | hget <;> rw [hget] at hcase <;>
    exact home_pass i o (cases_pos hm) hcase

/-- The number of cases. -/
theorem cases_length : (cases regPrime (primes R) p).length = (p.length + 1) * primes R := by
  unfold cases
  rw [List.length_map, List.length_range]

/-- A pass that divides, when the state is at least the modulus. -/
theorem home_past (hm : Register.MentionsBelow p R)
    (h : Split p R s v q) (hv : (p.length + 1) * primes R ≤ v) (i o : List Nat) :
    Home .unbounded (pass (cases regPrime (primes R) p)) (five [v, 0, q + 1], i, o)
        (five [v - (p.length + 1) * primes R, 0, q + 2], i, o) ∧
      Split p R s (v - (p.length + 1) * primes R) (q + 1) := by
  have hrun := home_pass_past i o (cases regPrime (primes R) p) (cases_pos hm) q
    (v - (p.length + 1) * primes R)
  rw [cases_length, Nat.add_sub_cancel' hv] at hrun
  refine ⟨hrun, ?_⟩
  unfold Split at h ⊢
  rw [← h, Nat.mul_succ]
  omega

/-- Dividing until a case runs. -/
theorem home_divide (hm : Register.MentionsBelow p R)
    {b : (Int → Nat) × List Nat × List Nat} {i o : List Nat}
    (hlast : ∀ v q, Split p R s v q → v < (p.length + 1) * primes R →
      Home .unbounded (compile regPrime (primes R) p) (five [v, 0, q + 1], i, o) b)
    (v q : Nat) (h : Split p R s v q) :
    Home .unbounded (compile regPrime (primes R) p) (five [v, 0, q + 1], i, o) b := by
  induction v using Nat.strong_induction_on generalizing q with
  | _ v ih =>
      rcases Nat.lt_or_ge v ((p.length + 1) * primes R) with hlt | hge
      · exact hlast v q h hlt
      · have hpos : 0 < (p.length + 1) * primes R :=
          Nat.mul_pos (Nat.succ_pos _) (Register.packRange_pos _ _)
        rcases home_past hm h hge i o with ⟨hrun, hnext⟩
        exact home_while_step (five_ne 2 rfl) hrun (ih _ (by omega) _ hnext)

/-- If the machine halts, so does the loop, leaving the packed registers in
    cell `0`. -/
theorem home_compile (hm : Register.MentionsBelow p R) {u : Register.State}
    (hrun : Register.RunsTo p s u) (i o : List Nat) : ∀ v q, Split p R s v q →
    Home .unbounded (compile regPrime (primes R) p) (five [v, 0, q + 1], i, o)
      (five [packRange u.regs R, 0, 0], i, o) := by
  induction hrun with
  | halt s hs =>
      exact home_divide hm fun v q h hv =>
        home_while_once (five_ne 2 rfl) (home_stop hm h hv hs i o) (five_zero 2 rfl)
  | step s s' u hstep _ ih =>
      exact home_divide hm fun v q h hv =>
        home_while_step (five_ne 2 rfl) (home_step hm h hv hstep i o) (ih _ 0 (split_next s'))

/-- If the loop halts, so does the machine. -/
theorem runsTo_of_compile (hm : Register.MentionsBelow p R) {t : State} {i o : List Nat}
    (hsplit : Split p R s v q)
    (h : BigStep .unbounded (compile regPrime (primes R) p) ⟨0, five [v, 0, q + 1], i, o⟩ t) :
    ∃ u, Register.RunsTo p s u := by
  refine home_while_induct (a := (five [v, 0, q + 1], i, o))
    (P := fun a => ∀ s v q, Split p R s v q → a = (five [v, 0, q + 1], i, o) →
      ∃ u, Register.RunsTo p s u) ?_ h s v q hsplit rfl
  rintro _ ih s v q hs rfl
  rcases Nat.lt_or_ge v ((p.length + 1) * primes R) with hlt | hge
  · cases hstep : Register.step p s with
    | some s' =>
        rcases ih (five_ne 2 rfl) _ (home_step hm hs hlt hstep i o) s' _ 0 (split_next s') rfl
          with ⟨u, hu⟩
        exact ⟨u, .step _ _ _ hstep hu⟩
    | none => exact ⟨s, .halt s ((Register.step_eq_none_iff p s).mp hstep)⟩
  · rcases home_past hm hs hge i o with ⟨hrun, hnext⟩
    exact ih (five_ne 2 rfl) _ hrun s _ _ hnext rfl

end Machine

section InputOutput

/-- The loader reads `n` and packs it. -/
theorem home_load (L n : Nat) (i o : List Nat) :
    Home .unbounded (load L) (five [0, 0, 0], n :: i, o) (five [L * 2 ^ n, 0, 1], i, o) := by
  have hread : Home .unbounded (atCell 2 [.read]) (five [0, 0, 0], n :: i, o)
      (five [0, 0, n], i, o) := by
    have h := home_read .unbounded 2 (five [0, 0, 0]) (n :: i) o
    have hset := update_row (fun _ => 0) 0 (l := [0, 0, 0]) (n := 2) (Nat.lt_succ_self 2) n
    unfold five at h ⊢
    change Home _ _ _ (Function.update (row (fun _ => 0) 0 [0, 0, 0]) (0 + (2 : Nat)) n, i, o)
      at h
    rwa [hset] at h
  -- Multiplying cell `0`, by way of cell `1`.
  have hscale : ∀ a x c, Home .unbounded (whileCell 0 (decsAt 0 1 ++ incsAt 1 a) ++
      whileCell 1 (decsAt 1 1 ++ incsAt 0 1)) (five [x, 0, c], i, o) (five [a * x, 0, c], i, o) :=
    fun a x c => by
      have h := home_out i o a x 0 c
      have h' := home_back i o 0 (a * x) c
      rw [Nat.zero_add] at h h'
      exact home_append h h'
  have hpow := home_countLoop (cells := .unbounded) (z := 2)
    (body := decsAt 2 1 ++ (whileCell 0 (decsAt 0 1 ++ incsAt 1 2) ++
      whileCell 1 (decsAt 1 1 ++ incsAt 0 1)))
    (fun m => (five [2 ^ (n - m), 0, m], i, o)) (five_zero 2 rfl) n fun m hm =>
      ⟨five_ne 2 rfl, by
        have h := hscale 2 (2 ^ (n - (m + 1))) m
        rw [← Nat.pow_succ', show (n - (m + 1)).succ = n - m by omega] at h
        exact home_append (five_decs (l := [2 ^ (n - (m + 1)), 0, m + 1]) (n := 2) i o m
          (Nat.lt_succ_self 2) rfl) h⟩
  change Home _ _ (five [2 ^ (n - n), 0, n], i, o) (five [2 ^ n, 0, 0], i, o) at hpow
  rw [Nat.sub_self] at hpow
  have hmul := home_append (hscale L (2 ^ n) 0)
    (five_incs (l := [L * 2 ^ n, 0, 0]) (n := 2) (k := 1) i o 1 (Nat.lt_succ_self 2) rfl)
  rw [List.append_assoc] at hmul
  exact home_append hread (home_append
    (five_incs (l := [0, 0, n]) (n := 0) i o 1 (Nat.succ_pos 2) rfl) (home_append hpow hmul))

/-- The printer writes `x`, given `2 ^ x`. -/
theorem home_print (x : Nat) (i o : List Nat) :
    Home .unbounded print (five [2 ^ x, 0, 0], i, o) (five [0, 0, x], i, x :: o) := by
  have hlog := home_countLoop (cells := .unbounded) (z := 0)
    (body := decsAt 0 1 ++ (whileCell 0 (decsAt 0 2 ++ incsAt 1 1) ++
      (whileCell 1 (decsAt 1 1 ++ incsAt 0 1) ++ incsAt 2 1)))
    (fun m => (five [2 ^ m - 1, 0, x - m], i, o)) (five_zero 0 rfl) x fun m hm => by
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      have hval : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by rw [Nat.pow_succ]; omega
      have hback := home_back i o 0 (2 ^ m - 1) (x - (m + 1))
      rw [Nat.zero_add] at hback
      dsimp only
      rw [hval]
      exact ⟨five_ne (l := [2 * (2 ^ m - 1) + 1, 0, x - (m + 1)]) (i := i) (o := o) 0 rfl,
        home_append (five_decs (l := [2 * (2 ^ m - 1) + 1, 0, x - (m + 1)]) (n := 0) i o
          (2 * (2 ^ m - 1)) (Nat.succ_pos 2) rfl) (home_append (home_half i o _ _)
        (home_append hback (five_incs (l := [2 ^ m - 1, 0, x - (m + 1)]) (n := 2) i o
          (x - m) (Nat.lt_succ_self 2) (show x - (m + 1) + 1 = x - m by omega))))⟩
  change Home _ _ (five [2 ^ x - 1, 0, x - x], i, o) (five [0, 0, x], i, o) at hlog
  rw [Nat.sub_self] at hlog
  refine home_append (five_decs (l := [2 ^ x, 0, 0]) (n := 0) i o (2 ^ x - 1)
    (Nat.succ_pos 2) (Nat.sub_add_cancel (Nat.two_pow_pos x)).symm)
    (home_append hlog (home_atCell (.cmd (congrArg some ?_) (.nil _))))
  refine State.ext rfl rfl rfl ?_
  exact congrArg (· :: o) (five_cell [0, 0, x] 2)

end InputOutput

section Frames

/-- The dispatch stays in the three cells. -/
theorem frame_dispatch : ∀ table : List (Nat × Nat × Nat), Frame (dispatch table) 0 0 2
  | [] => fapp (frame_incsAt (by decide) (by decide) _)
      (frame_whileCell (by decide) (by decide) (fapp (frame_decsAt (by decide) (by decide) _)
        (frame_incsAt (by decide) (by decide) _)))
  | (_, _, _) :: rest => fapp
      (frame_whileCell (by decide) (by decide) (fapp (frame_decsAt (by decide) (by decide) _)
        (frame_incsAt (by decide) (by decide) _)))
      (fapp (frame_incsAt (by decide) (by decide) _) (fapp
        (frame_incsAt (by decide) (by decide) _)
        (frame_whileCell (by decide) (by decide) (fapp (frame_decsAt (by decide) (by decide) _)
          (fapp (frame_decsAt (by decide) (by decide) _) (fapp
            (frame_whileCell (by decide) (by decide) (fapp
              (frame_decsAt (by decide) (by decide) _) (frame_incsAt (by decide) (by decide) _)))
            (fapp (frame_decsAt (by decide) (by decide) _) (frame_dispatch rest))))))))

/-- So does the whole program. -/
theorem frame_program (pr : Nat → Nat) (P : Nat) (p : Register.Program) :
    Frame (program pr P p) 0 0 2 := by
  have hd (q : Int) (k : Nat) (h0 : 0 ≤ q := by decide) (h3 : q ≤ 2 := by decide) :
      Frame (decsAt q k) 0 0 2 := frame_decsAt h0 h3 k
  have hi (q : Int) (k : Nat) (h0 : 0 ≤ q := by decide) (h3 : q ≤ 2 := by decide) :
      Frame (incsAt q k) 0 0 2 := frame_incsAt h0 h3 k
  have hw (q : Int) {body : Program} (h : Frame body 0 0 2) (h0 : 0 ≤ q := by decide)
      (h3 : q ≤ 2 := by decide) : Frame (whileCell q body) 0 0 2 := frame_whileCell h0 h3 h
  have hread : Frame (atCell 2 [.read]) 0 0 2 := frame_atCell (by decide) (by decide)
    ⟨0, 0, 0, by norm_num [disp], by decide, by decide, by decide⟩
  have hwrite : Frame (atCell 2 [.write]) 0 0 2 := frame_atCell (by decide) (by decide)
    ⟨0, 0, 0, by norm_num [disp], by decide, by decide, by decide⟩
  have hback := hw 1 (fapp (hd 1 1) (hi 0 1))
  refine fapp (fapp hread (fapp (hi 0 1) (fapp (hw 2 (fapp (hd 2 1) (fapp
    (hw 0 (fapp (hd 0 1) (hi 1 2))) hback))) (fapp (hw 0 (fapp (hd 0 1) (hi 1 _)))
      (fapp hback (hi 2 1)))))) (fapp (b := 0) ?_ ?_)
  · exact hw 2 (fapp (hd 2 1) (fapp (frame_dispatch _) hback))
  · exact fapp (hd 0 1) (fapp (hw 0 (fapp (hd 0 1) (fapp (hw 0 (fapp (hd 0 2) (hi 1 1)))
      (fapp hback (hi 2 1))))) hwrite)

end Frames

/-- Three cells compute every partial recursive function: for each `f` there is a
    program that never leaves cells `0` to `2`, halts on input `n` exactly when
    `f n` is defined, and writes just its value. -/
theorem packed_computes {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ (B : Program), Frame B 0 0 2 ∧ ∀ (n : Nat),
      ((∃ t, RunsTo (B, { State.mkEmpty with input := [n] }) t) ↔ (f n).Dom) ∧
      ∀ x ∈ f n, ∃ t, RunsTo (B, { State.mkEmpty with input := [n] }) t ∧ t.output = [x] := by
  rcases Register.machine_computes hf with ⟨U, hU⟩
  rcases Register.exists_mentionsBelow U with ⟨R₀, hR₀⟩
  have hm : Register.MentionsBelow U (R₀ + 1) := fun i hi => by
    have h := hR₀ i hi
    cases hc : U[i] with
    | inc r next => rw [hc] at h; exact Nat.lt_succ_of_lt h
    | jzdec r z nz => rw [hc] at h; exact Nat.lt_succ_of_lt h
    | halt => trivial
  have hstart : ∀ n, (Register.loopState n 0) =
      { pc := 0, regs := fun i => if i = 0 then n else 0 } := fun n => by
    refine Register.State.ext rfl (funext fun i => ?_)
    change (if i = 0 then n else if i = 1 then 0 else 0) = if i = 0 then n else 0
    split_ifs <;> rfl
  have hblank : (fun _ => 0 : Int → Nat) = five [0, 0, 0] := by
    funext j
    unfold five row
    split_ifs with hj
    · rfl
    · match (j - 0).toNat with
      | 0 | 1 | 2 => rfl
      | _ + 3 => rfl
  -- Loading leaves the machine's start state, not divided yet.
  have hload : ∀ n, Home .unbounded (load (U.length + 1)) (fun _ => 0, [n], [])
      (five [(U.length + 1) * 2 ^ n, 0, 1], [], []) := fun n =>
    hblank ▸ home_load (U.length + 1) n [] []
  have hsplit : ∀ n, Split U (R₀ + 1) (Register.loopState n 0) ((U.length + 1) * 2 ^ n) 0 :=
    fun n => by
      have h := split_next (p := U) (R := R₀ + 1) (Register.loopState n 0)
      rw [hstart, Register.packRange_init n (R₀ + 1) (Nat.succ_pos _)] at h
      rw [hstart]
      rwa [Nat.min_eq_left (Nat.zero_le _), Nat.add_zero] at h
  have hvalue : ∀ n, ∀ x ∈ f n, ∃ t,
      RunsTo (program regPrime (primes (R₀ + 1)) U, { State.mkEmpty with input := [n] }) t ∧
        t.output = [x] := fun n x hx => by
    rcases (hU n).2 x hx with ⟨u, hu, hregs⟩
    have hrun := home_compile hm hu [] [] _ 0 (hsplit n)
    rw [hregs, show Register.resultRegs x = fun i => if i = 0 then x else 0 from rfl,
      Register.packRange_init x (R₀ + 1) (Nat.succ_pos _)] at hrun
    have h := home_append (hload n) (home_append hrun (home_print x [] []))
    exact ⟨_, (runsToWith_unbounded_iff _ _).mp (bigStep_iff_runsToWith.mp h), rfl⟩
  refine ⟨program regPrime (primes (R₀ + 1)) U, frame_program _ _ _, fun n =>
    ⟨⟨fun ⟨t, ht⟩ => ?_, fun hd => ?_⟩, hvalue n⟩⟩
  · have h := bigStep_iff_runsToWith.mpr ((runsToWith_unbounded_iff _ _).mpr ht)
    rcases bigStep_append_inv h _ _ rfl with ⟨v, hv, hrest⟩
    cases bigStep_deterministic hv (hload n)
    rcases bigStep_append_inv hrest _ _ rfl with ⟨w, hw, -⟩
    exact (hU n).1.mp (runsTo_of_compile hm (hsplit n) hw)
  · rcases Part.dom_iff_mem.mp hd with ⟨x, hx⟩
    rcases hvalue n x hx with ⟨t, ht, _⟩
    exact ⟨t, ht⟩

end Packed

end LeanBF
