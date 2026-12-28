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
# Four Cells Are Enough

`Packed.program` follows a register machine both ways and stays in cells `0` to
`3`, so every partial recursive function has a program that uses four cells
(`packed_computes`).

A pass of the main loop does one of two things. While the state is at least the
modulus, it subtracts the modulus and adds one to the quotient. Otherwise it
takes one step of the machine. `Split` holds through both, so a run of the loop
is read off pass by pass, and nothing has to count the passes.

## Main definitions

* `primes`: The product of the first primes.
* `Split`: The state, divided part way.

## Theorems

* `home_scale`: Moving a multiple of the quotient.
* `home_finish`: Leaving the packed registers.
* `home_move`: Moving the next state to cell `0`.
* `home_dispatch`: Running the case for the remainder.
* `home_dispatch_past`: Dividing once.
* `home_pass`: A pass that runs a case.
* `home_pass_past`: A pass that divides.
* `home_while_induct`: Reading a run of a loop backwards.
* `split_div`: What the remainder says about the state.
* `cases_get`: The case for a remainder.
* `split_next`: A state that has not been divided yet.
* `dvd_primes`: Each prime divides their product.
* `home_step`: A pass that takes a step.
* `home_stop`: The last pass.
* `cases_length`: The number of cases.
* `home_past`: A pass that divides keeps the state.
* `home_divide`: Dividing until a case runs.
* `home_compile`: The loop follows the machine.
* `runsTo_of_compile`: If the loop halts, so does the machine.
* `home_load`: The loader.
* `home_print`: The printer.
* `frame_scale`: A multiple stays in four cells.
* `frame_action`: So does a case.
* `frame_dispatch`: So does the dispatch.
* `frame_program`: So does the whole program.
* `packed_computes`: Four cells compute every partial recursive function.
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

/-- Moving a multiple of the quotient, plus a constant, to cell `3`. -/
theorem home_scale (a b q : Nat) :
    Home .unbounded (scale a b) (five [0, 0, q, 0], i, o) (five [0, 0, 0, a * q + b], i, o) := by
  have h := home_countLoop (cells := .unbounded) (z := 2) (body := decsAt 2 1 ++ incsAt 3 a)
    (fun m => (five [0, 0, m, a * (q - m)], i, o)) (five_zero 2 rfl) q fun m hm =>
      ⟨five_ne 2 rfl,
        home_append (five_decs (l := [0, 0, m + 1, a * (q - (m + 1))]) (n := 2) i o m
          (Nat.lt_of_sub_eq_succ rfl) rfl)
        (five_incs (l := [0, 0, m, a * (q - (m + 1))]) (n := 3) i o (a * (q - m))
          (Nat.lt_succ_self 3) (by
            change a * (q - (m + 1)) + a = a * (q - m)
            rw [← Nat.mul_succ, show (q - (m + 1)).succ = q - m by omega]))⟩
  change Home _ _ (five [0, 0, q, a * (q - q)], i, o) _ at h
  rw [Nat.sub_self, Nat.mul_zero] at h
  exact home_append h (five_incs (l := [0, 0, 0, a * q]) (n := 3) i o (a * q + b)
    (Nat.lt_succ_self 3) rfl)

/-- Leaving a multiple of the quotient, plus a constant, in cell `2`. -/
theorem home_finish (a b q : Nat) :
    Home .unbounded (finish a b) (five [0, 0, q, 0], i, o) (five [0, 0, a * q + b, 0], i, o) := by
  have h := home_countLoop (cells := .unbounded) (z := 3) (body := decsAt 3 1 ++ incsAt 2 1)
    (fun m => (five [0, 0, a * q + b - m, m], i, o)) (five_zero 3 rfl) (a * q + b) fun m hm =>
      ⟨five_ne 3 rfl,
        home_append (five_decs (l := [0, 0, a * q + b - (m + 1), m + 1]) (n := 3) i o m
          (Nat.lt_succ_self 3) rfl)
        (five_incs (l := [0, 0, a * q + b - (m + 1), m]) (n := 2) i o (a * q + b - m)
          (Nat.lt_of_sub_eq_succ rfl)
          (show a * q + b - (m + 1) + 1 = a * q + b - m by omega))⟩
  change Home _ _ (five [0, 0, a * q + b - (a * q + b), a * q + b], i, o) _ at h
  rw [Nat.sub_self] at h
  exact home_append (home_scale i o a b q) h

/-- Moving the next state to cell `0`. -/
theorem home_move (x y : Nat) :
    Home .unbounded (whileCell 3 (decsAt 3 1 ++ incsAt 0 1)) (five [0, 0, x, y], i, o)
      (five [y, 0, x, 0], i, o) := by
  have h := home_countLoop (cells := .unbounded) (z := 3) (body := decsAt 3 1 ++ incsAt 0 1)
    (fun m => (five [y - m, 0, x, m], i, o)) (five_zero 3 rfl) y fun m hm =>
      ⟨five_ne 3 rfl,
        home_append (five_decs (l := [y - (m + 1), 0, x, m + 1]) (n := 3) i o m
          (Nat.lt_succ_self 3) rfl)
        (five_incs (l := [y - (m + 1), 0, x, m]) (n := 0) i o (y - m) (Nat.succ_pos 3)
          (show y - (m + 1) + 1 = y - m by omega))⟩
  change Home _ _ (five [y - y, 0, x, y], i, o) _ at h
  rwa [Nat.sub_self] at h

/-- Cell `0` counts down to its case, which runs. -/
theorem home_dispatch {q x y : Nat} : ∀ (table : List Program) (v : Nat) {c : Program},
    table[v]? = some c → Home .unbounded c (five [0, 0, q, 0], i, o) (five [0, 0, x, y], i, o) →
      Home .unbounded (dispatch table) (five [v, 0, q, 0], i, o) (five [0, 0, x, y], i, o)
  | [], _, _, h, _ => by cases h
  | first :: rest, 0, _, h, hc => by
      cases h
      exact home_append (five_incs (l := [0, 0, q, 0]) (n := 1) i o 1
          (Nat.lt_of_sub_eq_succ rfl) rfl) <|
        home_append (home_while_zero (five_zero 0 rfl)) <|
        home_while_once (five_ne 1 rfl)
          (home_append (five_decs (l := [0, 1, q, 0]) (n := 1) i o 0
            (Nat.lt_of_sub_eq_succ rfl) rfl) hc) (five_zero 1 rfl)
  | first :: rest, v + 1, _, h, hc =>
      home_append (five_incs (l := [v + 1, 0, q, 0]) (n := 1) i o 1
        (Nat.lt_of_sub_eq_succ rfl) rfl) <|
      home_append (home_while_once (b := (five [0, 0, x, y], i, o)) (five_ne 0 rfl)
        (home_append (five_decs (l := [v + 1, 1, q, 0]) (n := 0) i o v (Nat.succ_pos 3) rfl) <|
          home_append (five_decs (l := [v, 1, q, 0]) (n := 1) i o 0
            (Nat.lt_of_sub_eq_succ rfl) rfl) (home_dispatch rest v h hc))
        (five_zero 0 rfl)) (home_while_zero (five_zero 1 rfl))

/-- Past the last case, add one to the quotient. -/
theorem home_dispatch_past (q : Nat) : ∀ (table : List Program) (e : Nat),
    Home .unbounded (dispatch table) (five [table.length + e, 0, q, 0], i, o)
      (five [0, 0, q + 1, e + 1], i, o)
  | [], e => by
      have h := home_countLoop (cells := .unbounded) (z := 0) (body := decsAt 0 1 ++ incsAt 3 1)
        (fun m => (five [m, 0, q, e + 1 - m], i, o)) (five_zero 0 rfl) e fun m hm =>
          ⟨five_ne 0 rfl,
            home_append (five_decs (l := [m + 1, 0, q, e + 1 - (m + 1)]) (n := 0) i o m
              (Nat.succ_pos 3) rfl)
            (five_incs (l := [m, 0, q, e + 1 - (m + 1)]) (n := 3) i o (e + 1 - m)
              (Nat.lt_succ_self 3) (show e + 1 - (m + 1) + 1 = e + 1 - m by omega))⟩
      change Home _ _ (five [e, 0, q, e + 1 - e], i, o) _ at h
      rw [show e + 1 - e = 1 by omega] at h
      rw [List.length_nil, Nat.zero_add]
      exact home_append (five_incs (l := [e, 0, q, 0]) (n := 3) i o 1 (Nat.lt_succ_self 3) rfl)
        (home_append h (five_incs (l := [0, 0, q, e + 1]) (n := 2) i o (q + 1)
          (Nat.lt_of_sub_eq_succ rfl) rfl))
  | first :: rest, e => by
      rw [List.length_cons, show rest.length + 1 + e = rest.length + e + 1 by omega]
      exact home_append (five_incs (l := [rest.length + e + 1, 0, q, 0]) (n := 1) i o 1
          (Nat.lt_of_sub_eq_succ rfl) rfl) <|
        home_append (home_while_once (b := (five [0, 0, q + 1, e + 1], i, o)) (five_ne 0 rfl)
          (home_append (five_decs (l := [rest.length + e + 1, 1, q, 0]) (n := 0) i o
            (rest.length + e) (Nat.succ_pos 3) rfl) <|
            home_append (five_decs (l := [rest.length + e, 1, q, 0]) (n := 1) i o 0
              (Nat.lt_of_sub_eq_succ rfl) rfl) (home_dispatch_past q rest e))
          (five_zero 0 rfl)) (home_while_zero (five_zero 1 rfl))

/-- A pass that runs a case. -/
theorem home_pass {table : List Program} {v q x y : Nat} {c : Program} (h : table[v]? = some c)
    (hc : Home .unbounded c (five [0, 0, q, 0], i, o) (five [0, 0, x, y], i, o)) :
    Home .unbounded (pass table) (five [v + 1, 0, q, 0], i, o) (five [y, 0, x, 0], i, o) :=
  home_append (five_decs (l := [v + 1, 0, q, 0]) (n := 0) i o v (Nat.succ_pos 3) rfl)
    (home_append (home_dispatch i o table v h hc) (home_move i o x y))

/-- A pass that divides. -/
theorem home_pass_past (table : List Program) (q e : Nat) :
    Home .unbounded (pass table) (five [table.length + e + 1, 0, q, 0], i, o)
      (five [e + 1, 0, q + 1, 0], i, o) :=
  home_append (five_decs (l := [table.length + e + 1, 0, q, 0]) (n := 0) i o (table.length + e)
    (Nat.succ_pos 3) rfl)
    (home_append (home_dispatch_past i o q table e) (home_move i o (q + 1) (e + 1)))

end Blocks

/-- Reading a run of a loop backwards. To show `P` of where a halting loop
    starts, it is enough to show it from `P` of where one pass leads. -/
theorem home_while_induct {cells : Cells} {body : Program}
    {P : (Int → Nat) × List Nat × List Nat → Prop}
    (hP : ∀ a, (a.1 0 ≠ 0 → ∀ b, Home cells body a b → P b) → P a)
    {a : (Int → Nat) × List Nat × List Nat} {t : State}
    (h : BigStep cells (whileCell 0 body) ⟨0, a.1, a.2.1, a.2.2⟩ t) : P a := by
  rcases bigStep_append_inv h _ _ rfl with ⟨v, hv, -⟩
  rcases bigStep_append_inv hv _ _ rfl with ⟨w, hw, hloop⟩
  cases bigStep_deterministic hw (bigStep_movePtr cells 0 0 _ _ _)
  generalize hprog : [Instruction.loop (Compiler.movePtr 0 0 ++ body ++
    Compiler.movePtr 0 0)] = prog at hloop
  generalize hst : (⟨0, a.1, a.2.1, a.2.2⟩ : State) = st at hloop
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
      have hpass := bigStep_append (bigStep_append (bigStep_movePtr cells 0 0 _ _ _) hb)
        (bigStep_movePtr cells 0 0 _ _ _)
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

/-- A pass that takes a step. -/
theorem home_step (hm : Register.MentionsBelow p R) (h : Split p R s v q)
    (hv : v < (p.length + 1) * primes R) (hstep : Register.step p s = some s') (i o : List Nat) :
    Home .unbounded (pass (cases regPrime (primes R) p)) (five [v + 1, 0, q, 0], i, o)
      (five [(p.length + 1) * packRange s'.regs R + min s'.pc p.length + 1, 0, 0, 0], i, o) := by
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
          have hrun := home_pass i o hcase (home_scale i o _ _ q)
          rw [show (p.length + 1) * (regPrime r * primes R) * q +
              ((p.length + 1) * (regPrime r * d) + min next p.length + 1)
              = (p.length + 1) * (regPrime r * (primes R * q + d)) + min next p.length + 1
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
            have hrun := home_pass i o hcase (home_scale i o _ _ q)
            rw [show (p.length + 1) * primes R * q + ((p.length + 1) * d + min z p.length + 1)
                = (p.length + 1) * (primes R * q + d) + min z p.length + 1 by ring, hg] at hrun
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
            have hrun := home_pass i o hcase (home_scale i o _ _ q)
            rw [show (p.length + 1) * P' * q + ((p.length + 1) * d' + min n p.length + 1)
                = (p.length + 1) * (P' * q + d') + min n p.length + 1 by ring, hnew] at hrun
            exact hrun

/-- The last pass leaves the packed registers in cell `2`. -/
theorem home_stop (h : Split p R s v q) (hv : v < (p.length + 1) * primes R)
    (hstop : (p : List Register.Instruction)[s.pc]? = some .halt ∨
      (p : List Register.Instruction)[s.pc]? = none) (i o : List Nat) :
    Home .unbounded (pass (cases regPrime (primes R) p)) (five [v + 1, 0, q, 0], i, o)
      (five [0, 0, packRange s.regs R, 0], i, o) := by
  have hcase := cases_get h hv
  have hrun := home_finish i o (primes R) (v / (p.length + 1)) q
  rw [(split_div h).2] at hrun
  rcases hstop with hget | hget <;> rw [hget] at hcase <;> exact home_pass i o hcase hrun

/-- The number of cases. -/
theorem cases_length : (cases regPrime (primes R) p).length = (p.length + 1) * primes R := by
  unfold cases
  rw [List.length_map, List.length_range]

/-- A pass that divides, when the state is at least the modulus. -/
theorem home_past (h : Split p R s v q) (hv : (p.length + 1) * primes R ≤ v) (i o : List Nat) :
    Home .unbounded (pass (cases regPrime (primes R) p)) (five [v + 1, 0, q, 0], i, o)
        (five [v - (p.length + 1) * primes R + 1, 0, q + 1, 0], i, o) ∧
      Split p R s (v - (p.length + 1) * primes R) (q + 1) := by
  have hrun := home_pass_past i o (cases regPrime (primes R) p) q
    (v - (p.length + 1) * primes R)
  rw [cases_length, Nat.add_sub_cancel' hv] at hrun
  refine ⟨hrun, ?_⟩
  unfold Split at h ⊢
  rw [← h, Nat.mul_succ]
  omega

/-- Dividing until a case runs. -/
theorem home_divide {b : (Int → Nat) × List Nat × List Nat} {i o : List Nat}
    (hlast : ∀ v q, Split p R s v q → v < (p.length + 1) * primes R →
      Home .unbounded (compile regPrime (primes R) p) (five [v + 1, 0, q, 0], i, o) b)
    (v q : Nat) (h : Split p R s v q) :
    Home .unbounded (compile regPrime (primes R) p) (five [v + 1, 0, q, 0], i, o) b := by
  induction v using Nat.strong_induction_on generalizing q with
  | _ v ih =>
      rcases Nat.lt_or_ge v ((p.length + 1) * primes R) with hlt | hge
      · exact hlast v q h hlt
      · have hpos : 0 < (p.length + 1) * primes R :=
          Nat.mul_pos (Nat.succ_pos _) (Register.packRange_pos _ _)
        rcases home_past h hge i o with ⟨hrun, hnext⟩
        exact home_while_step (five_ne 0 rfl) hrun (ih _ (by omega) _ hnext)

/-- If the machine halts, so does the loop, leaving the packed registers in
    cell `2`. -/
theorem home_compile (hm : Register.MentionsBelow p R) {u : Register.State}
    (hrun : Register.RunsTo p s u) (i o : List Nat) : ∀ v q, Split p R s v q →
    Home .unbounded (compile regPrime (primes R) p) (five [v + 1, 0, q, 0], i, o)
      (five [0, 0, packRange u.regs R, 0], i, o) := by
  induction hrun with
  | halt s hs =>
      exact home_divide fun v q h hv =>
        home_while_once (five_ne 0 rfl) (home_stop h hv hs i o) (five_zero 0 rfl)
  | step s s' u hstep _ ih =>
      exact home_divide fun v q h hv =>
        home_while_step (five_ne 0 rfl) (home_step hm h hv hstep i o) (ih _ 0 (split_next s'))

/-- If the loop halts, so does the machine. -/
theorem runsTo_of_compile (hm : Register.MentionsBelow p R) {t : State} {i o : List Nat}
    (hsplit : Split p R s v q)
    (h : BigStep .unbounded (compile regPrime (primes R) p) ⟨0, five [v + 1, 0, q, 0], i, o⟩ t) :
    ∃ u, Register.RunsTo p s u := by
  refine home_while_induct (a := (five [v + 1, 0, q, 0], i, o))
    (P := fun a => ∀ s v q, Split p R s v q → a = (five [v + 1, 0, q, 0], i, o) →
      ∃ u, Register.RunsTo p s u) ?_ h s v q hsplit rfl
  rintro _ ih s v q hs rfl
  rcases Nat.lt_or_ge v ((p.length + 1) * primes R) with hlt | hge
  · cases hstep : Register.step p s with
    | some s' =>
        rcases ih (five_ne 0 rfl) _ (home_step hm hs hlt hstep i o) s' _ 0 (split_next s') rfl
          with ⟨u, hu⟩
        exact ⟨u, .step _ _ _ hstep hu⟩
    | none => exact ⟨s, .halt s ((Register.step_eq_none_iff p s).mp hstep)⟩
  · rcases home_past hs hge i o with ⟨hrun, hnext⟩
    exact ih (five_ne 0 rfl) _ hrun s _ _ hnext rfl

end Machine

section InputOutput

/-- The loader reads `n` and packs it. -/
theorem home_load (L n : Nat) (i o : List Nat) :
    Home .unbounded (load L) (five [0, 0, 0, 0], n :: i, o)
      (five [L * 2 ^ n + 1, 0, 0, 0], i, o) := by
  have hread : Home .unbounded (atCell 3 [.read]) (five [0, 0, 0, 0], n :: i, o)
      (five [0, 0, 0, n], i, o) := by
    have h := home_read .unbounded 3 (five [0, 0, 0, 0]) (n :: i) o
    have hset := update_row (fun _ => 0) 0 (l := [0, 0, 0, 0]) (n := 3) (Nat.lt_succ_self 3) n
    unfold five at h ⊢
    change Home _ _ _ (Function.update (row (fun _ => 0) 0 [0, 0, 0, 0]) (0 + (3 : Nat)) n, i, o)
      at h
    rwa [hset] at h
  have hdouble : ∀ a c, Home .unbounded (whileCell 2 (decsAt 2 1 ++ incsAt 1 2))
      (five [0, 0, a, c], i, o) (five [0, 2 * a, 0, c], i, o) := fun a c => by
    have h := home_countLoop (cells := .unbounded) (z := 2) (body := decsAt 2 1 ++ incsAt 1 2)
      (fun m => (five [0, 2 * (a - m), m, c], i, o)) (five_zero 2 rfl) a fun m hm =>
        ⟨five_ne 2 rfl,
          home_append (five_decs (l := [0, 2 * (a - (m + 1)), m + 1, c]) (n := 2) i o m
            (Nat.lt_of_sub_eq_succ rfl) rfl)
          (five_incs (l := [0, 2 * (a - (m + 1)), m, c]) (n := 1) i o (2 * (a - m))
            (Nat.lt_of_sub_eq_succ rfl)
            (show 2 * (a - (m + 1)) + 2 = 2 * (a - m) by omega))⟩
    change Home _ _ (five [0, 2 * (a - a), a, c], i, o) _ at h
    rwa [Nat.sub_self] at h
  have hback : ∀ a c, Home .unbounded (whileCell 1 (decsAt 1 1 ++ incsAt 2 1))
      (five [0, a, 0, c], i, o) (five [0, 0, a, c], i, o) := fun a c => by
    have h := home_countLoop (cells := .unbounded) (z := 1) (body := decsAt 1 1 ++ incsAt 2 1)
      (fun m => (five [0, m, a - m, c], i, o)) (five_zero 1 rfl) a fun m hm =>
        ⟨five_ne 1 rfl,
          home_append (five_decs (l := [0, m + 1, a - (m + 1), c]) (n := 1) i o m
            (Nat.lt_of_sub_eq_succ rfl) rfl)
          (five_incs (l := [0, m, a - (m + 1), c]) (n := 2) i o (a - m)
            (Nat.lt_of_sub_eq_succ rfl) (show a - (m + 1) + 1 = a - m by omega))⟩
    change Home _ _ (five [0, a, a - a, c], i, o) _ at h
    rwa [Nat.sub_self] at h
  have hpow := home_countLoop (cells := .unbounded) (z := 3)
    (body := decsAt 3 1 ++ (whileCell 2 (decsAt 2 1 ++ incsAt 1 2) ++
      whileCell 1 (decsAt 1 1 ++ incsAt 2 1)))
    (fun m => (five [0, 0, 2 ^ (n - m), m], i, o)) (five_zero 3 rfl) n fun m hm =>
      ⟨five_ne 3 rfl, by
        have hb := hback (2 * 2 ^ (n - (m + 1))) m
        rw [← Nat.pow_succ', show (n - (m + 1)).succ = n - m by omega] at hb
        refine home_append (five_decs (l := [0, 0, 2 ^ (n - (m + 1)), m + 1]) (n := 3) i o m
          (Nat.lt_succ_self 3) rfl) (home_append (hdouble _ m) ?_)
        rwa [← Nat.pow_succ', show (n - (m + 1)).succ = n - m by omega]⟩
  change Home _ _ (five [0, 0, 2 ^ (n - n), n], i, o) (five [0, 0, 2 ^ n, 0], i, o) at hpow
  rw [Nat.sub_self] at hpow
  have hmul := home_countLoop (cells := .unbounded) (z := 2) (body := decsAt 2 1 ++ incsAt 0 L)
    (fun m => (five [L * (2 ^ n - m) + 1, 0, m, 0], i, o)) (five_zero 2 rfl) (2 ^ n) fun m hm =>
      ⟨five_ne 2 rfl,
        home_append (five_decs (l := [L * (2 ^ n - (m + 1)) + 1, 0, m + 1, 0]) (n := 2) i o m
          (Nat.lt_of_sub_eq_succ rfl) rfl)
        (five_incs (l := [L * (2 ^ n - (m + 1)) + 1, 0, m, 0]) (n := 0) i o (L * (2 ^ n - m) + 1)
          (Nat.succ_pos 3) (by
            change L * (2 ^ n - (m + 1)) + 1 + L = L * (2 ^ n - m) + 1
            rw [show 2 ^ n - m = 2 ^ n - (m + 1) + 1 by omega, Nat.mul_succ]
            omega))⟩
  change Home _ _ (five [L * (2 ^ n - 2 ^ n) + 1, 0, 2 ^ n, 0], i, o) _ at hmul
  rw [Nat.sub_self] at hmul
  exact home_append hread (home_append
    (five_incs (l := [0, 0, 0, n]) (n := 2) i o 1 (Nat.lt_of_sub_eq_succ rfl) rfl)
    (home_append hpow (home_append
      (five_incs (l := [0, 0, 2 ^ n, 0]) (n := 0) i o 1 (Nat.succ_pos 3) rfl) hmul)))

/-- The printer writes `x`, given `2 ^ x`. -/
theorem home_print (x : Nat) (i o : List Nat) :
    Home .unbounded print (five [0, 0, 2 ^ x, 0], i, o) (five [x, 0, 0, 0], i, x :: o) := by
  have hhalve : ∀ a c, Home .unbounded (whileCell 2 (decsAt 2 2 ++ incsAt 1 1))
      (five [c, 0, 2 * a, 0], i, o) (five [c, a, 0, 0], i, o) := fun a c => by
    have h := home_countLoop (cells := .unbounded) (z := 2) (body := decsAt 2 2 ++ incsAt 1 1)
      (fun m => (five [c, a - m, 2 * m, 0], i, o)) (five_zero 2 rfl) a fun m hm =>
        ⟨five_ne (k := 2 * m + 1) 2 rfl,
          home_append (five_decs (l := [c, a - (m + 1), 2 * (m + 1), 0]) (n := 2) i o (2 * m)
            (Nat.lt_of_sub_eq_succ rfl) rfl)
          (five_incs (l := [c, a - (m + 1), 2 * m, 0]) (n := 1) i o (a - m)
            (Nat.lt_of_sub_eq_succ rfl) (show a - (m + 1) + 1 = a - m by omega))⟩
    change Home _ _ (five [c, a - a, 2 * a, 0], i, o) _ at h
    rwa [Nat.sub_self] at h
  have hback : ∀ a c, Home .unbounded (whileCell 1 (decsAt 1 1 ++ incsAt 2 1))
      (five [c, a, 0, 0], i, o) (five [c, 0, a, 0], i, o) := fun a c => by
    have h := home_countLoop (cells := .unbounded) (z := 1) (body := decsAt 1 1 ++ incsAt 2 1)
      (fun m => (five [c, m, a - m, 0], i, o)) (five_zero 1 rfl) a fun m hm =>
        ⟨five_ne 1 rfl,
          home_append (five_decs (l := [c, m + 1, a - (m + 1), 0]) (n := 1) i o m
            (Nat.lt_of_sub_eq_succ rfl) rfl)
          (five_incs (l := [c, m, a - (m + 1), 0]) (n := 2) i o (a - m)
            (Nat.lt_of_sub_eq_succ rfl) (show a - (m + 1) + 1 = a - m by omega))⟩
    change Home _ _ (five [c, a, a - a, 0], i, o) _ at h
    rwa [Nat.sub_self] at h
  have hlog := home_countLoop (cells := .unbounded) (z := 2)
    (body := decsAt 2 1 ++ (whileCell 2 (decsAt 2 2 ++ incsAt 1 1) ++
      (whileCell 1 (decsAt 1 1 ++ incsAt 2 1) ++ incsAt 0 1)))
    (fun m => (five [x - m, 0, 2 ^ m - 1, 0], i, o)) (five_zero 2 rfl) x fun m hm => by
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      have hval : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by rw [Nat.pow_succ]; omega
      dsimp only
      rw [hval]
      exact ⟨five_ne (l := [x - (m + 1), 0, 2 * (2 ^ m - 1) + 1, 0]) (i := i) (o := o) 2 rfl,
        home_append (five_decs (l := [x - (m + 1), 0, 2 * (2 ^ m - 1) + 1, 0]) (n := 2) i o
          (2 * (2 ^ m - 1)) (Nat.lt_of_sub_eq_succ rfl) rfl) (home_append (hhalve _ _)
        (home_append (hback _ _) (five_incs (l := [x - (m + 1), 0, 2 ^ m - 1, 0]) (n := 0) i o
          (x - m) (Nat.succ_pos 3) (show x - (m + 1) + 1 = x - m by omega))))⟩
  change Home _ _ (five [x - x, 0, 2 ^ x - 1, 0], i, o) (five [x, 0, 0, 0], i, o) at hlog
  rw [Nat.sub_self] at hlog
  refine home_append (five_decs (l := [0, 0, 2 ^ x, 0]) (n := 2) i o (2 ^ x - 1)
    (Nat.lt_of_sub_eq_succ rfl) (Nat.sub_add_cancel (Nat.two_pow_pos x)).symm)
    (home_append hlog (home_atCell (.cmd (congrArg some ?_) (.nil _))))
  refine State.ext rfl rfl rfl ?_
  exact congrArg (· :: o) (five_cell [x, 0, 0, 0] 0)

end InputOutput

section Frames

/-- A multiple stays in the four cells. -/
theorem frame_scale (a b : Nat) : Frame (scale a b) 0 0 3 :=
  fapp (frame_whileCell (by decide) (by decide) (fapp (frame_decsAt (by decide) (by decide) _)
    (frame_incsAt (by decide) (by decide) _))) (frame_incsAt (by decide) (by decide) _)

/-- So does a case. -/
theorem frame_action (pr : Nat → Nat) (P k h : Nat) (instr : Option Register.Instruction) :
    Frame (action pr P k h instr) 0 0 3 := by
  unfold action
  split
  · exact frame_scale _ _
  · split_ifs <;> exact frame_scale _ _
  all_goals exact fapp (frame_scale _ _) (frame_whileCell (by decide) (by decide)
    (fapp (frame_decsAt (by decide) (by decide) _) (frame_incsAt (by decide) (by decide) _)))

/-- So does the dispatch, if every case does. -/
theorem frame_dispatch : ∀ table : List Program, (∀ c ∈ table, Frame c 0 0 3) →
    Frame (dispatch table) 0 0 3
  | [], _ => fapp (frame_incsAt (by decide) (by decide) _) (fapp
      (frame_whileCell (by decide) (by decide) (fapp (frame_decsAt (by decide) (by decide) _)
        (frame_incsAt (by decide) (by decide) _))) (frame_incsAt (by decide) (by decide) _))
  | first :: rest, h => fapp (frame_incsAt (by decide) (by decide) _) (fapp
      (frame_whileCell (by decide) (by decide) (fapp (frame_decsAt (by decide) (by decide) _)
        (fapp (frame_decsAt (by decide) (by decide) _)
          (frame_dispatch rest fun c hc => h c (List.mem_cons_of_mem _ hc)))))
      (frame_whileCell (by decide) (by decide) (fapp (frame_decsAt (by decide) (by decide) _)
        (h first List.mem_cons_self))))

/-- So does the whole program. -/
theorem frame_program (pr : Nat → Nat) (P : Nat) (p : Register.Program) :
    Frame (program pr P p) 0 0 3 := by
  have hd (q : Int) (k : Nat) (h0 : 0 ≤ q := by decide) (h3 : q ≤ 3 := by decide) :
      Frame (decsAt q k) 0 0 3 := frame_decsAt h0 h3 k
  have hi (q : Int) (k : Nat) (h0 : 0 ≤ q := by decide) (h3 : q ≤ 3 := by decide) :
      Frame (incsAt q k) 0 0 3 := frame_incsAt h0 h3 k
  have hw (q : Int) {body : Program} (h : Frame body 0 0 3) (h0 : 0 ≤ q := by decide)
      (h3 : q ≤ 3 := by decide) : Frame (whileCell q body) 0 0 3 := frame_whileCell h0 h3 h
  have hread : Frame (atCell 3 [.read]) 0 0 3 := frame_atCell (by decide) (by decide)
    ⟨0, 0, 0, by norm_num [disp], by decide, by decide, by decide⟩
  have hwrite : Frame (atCell 0 [.write]) 0 0 3 := frame_atCell (by decide) (by decide)
    ⟨0, 0, 0, by norm_num [disp], by decide, by decide, by decide⟩
  have htable : ∀ c ∈ cases pr P p, Frame c 0 0 3 := fun c hc => by
    rcases List.mem_map.mp hc with ⟨_, _, rfl⟩
    exact frame_action _ _ _ _ _
  refine fapp (fapp hread (fapp (hi 2 1) (fapp (hw 3 (fapp (hd 3 1) (fapp
    (hw 2 (fapp (hd 2 1) (hi 1 2))) (hw 1 (fapp (hd 1 1) (hi 2 1))))))
    (fapp (hi 0 1) (hw 2 (fapp (hd 2 1) (hi 0 _)))))))
    (fapp (b := 0) ?_ ?_)
  · exact hw 0 (fapp (hd 0 1) (fapp (frame_dispatch _ htable) (hw 3 (fapp (hd 3 1) (hi 0 1)))))
  · exact fapp (hd 2 1) (fapp (hw 2 (fapp (hd 2 1) (fapp (hw 2 (fapp (hd 2 2) (hi 1 1)))
      (fapp (hw 1 (fapp (hd 1 1) (hi 2 1))) (hi 0 1))))) hwrite)

end Frames

/-- Four cells compute every partial recursive function: for each `f` there is a
    program that never leaves cells `0` to `3`, halts on input `n` exactly when
    `f n` is defined, and writes just its value. -/
theorem packed_computes {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ (B : Program), Frame B 0 0 3 ∧ ∀ (n : Nat),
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
  have hblank : (fun _ => 0 : Int → Nat) = five [0, 0, 0, 0] := by
    funext j
    unfold five row
    split_ifs with hj
    · rfl
    · match (j - 0).toNat with
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => rfl
  -- Loading leaves the machine's start state, not divided yet.
  have hload : ∀ n, Home .unbounded (load (U.length + 1)) (fun _ => 0, [n], [])
      (five [(U.length + 1) * 2 ^ n + 1, 0, 0, 0], [], []) := fun n =>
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
