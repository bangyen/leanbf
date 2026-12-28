/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.TuringIO
import LeanBF.Theory.Widen
import Mathlib.Computability.TMConfig
import Mathlib.Computability.TMToPartrec
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pi

/-!
# Every Computable Function at Turing Machine Speed

The compilers for the main theorems hold `2 ^ n` to work on `n`. Here is another
way to compute every partial recursive function, with no such number in it.
Mathlib compiles the function to a Turing machine that works in binary, and
`Core.TuringCompiler` compiles that to a program that takes a bounded number of
steps for each of its steps (`brainfuck_computes_binary`).

Numbers are read and written in binary, one symbol for each digit, and the first
symbol marks the end of the tape. The encoding is the same for all functions.
`Core.Widen` then spreads each cell over a block of cells that hold a bit, so the
result does not depend on the size of the cells.

## Main definitions

* `Symbol`: The alphabet of Mathlib's machine.
* `symbols`: A number in the alphabet of Mathlib's machine.

## Theorems

* `exists_numbering`: A finite type with a blank, numbered from the blank.
* `exists_finite_machine`: A machine that uses finitely many states, with
  states and symbols numbered.
* `symbols_main`: What is on the main stack in each symbol.
* `length_symbols`: A number has as many symbols as digits, and one more.
* `symbols_injective`: The encoding tells numbers apart.
* `symbols_ne`: No symbol of a number is the blank.
* `trCfg_tape`: The tape that belongs to one stack.
* `exists_machine`: Every partial recursive function has a machine.
* `toBits_injective`: Different lists have different bits.
* `packed_start`: The start of a program and of its translation.
* `turing_computes_bits`: Every machine has a program that is as fast, on cells of
  any size.
* `brainfuck_computes_binary`: And so a program that is as fast.
-/

namespace LeanBF

namespace Binary

open Turing Tm PartrecToTM2

/-- A finite type with a blank can be numbered with the blank at `0`. -/
theorem exists_numbering (α : Type) [Finite α] [Inhabited α] :
    ∃ (m : Nat) (e : α ≃ Fin (m + 1)), e default = 0 := by
  classical
  letI := Fintype.ofFinite α
  have hcard : Fintype.card α = Fintype.card α - 1 + 1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  let e := Fintype.equivFinOfCardEq hcard
  exact ⟨_, e.trans (Equiv.swap (e default) 0), Equiv.swap_apply_left _ _⟩

/-- A machine that uses finitely many states does the same with its states and
    symbols numbered. -/
theorem exists_finite_machine {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {m : Nat}
    (e : Γ ≃ Fin (m + 1)) (he : e default = 0) (M : TM0.Machine Γ Λ) (S : Finset Λ)
    (hS : TM0.Supports M ↑S) : ∃ (k : Nat) (M' : TM0.Machine (Fin (m + 1)) (Fin (k + 1))),
      ∀ l : List Γ, (∀ d ∈ Turing.eval (TM0.step M) (TM0.init l), ∃ d',
        d' ∈ Turing.eval (TM0.step M') (TM0.init (l.map e)) ∧
          d'.Tape = d.Tape.map ⟨e, he⟩) ∧
        ((Turing.eval (TM0.step M') (TM0.init (l.map e))).Dom →
          (Turing.eval (TM0.step M) (TM0.init l)).Dom) := by
  classical
  have hdef : (default : Λ) ∈ S := hS.1
  letI : Inhabited S := ⟨⟨default, hdef⟩⟩
  rcases exists_numbering S with ⟨k, g, hg⟩
  let g₁ : PointedMap Λ (Fin (k + 1)) :=
    ⟨fun q => if h : q ∈ S then g ⟨q, h⟩ else 0, (dif_pos hdef).trans hg⟩
  let g₂ : Fin (k + 1) → Λ := fun i => (g.symm i).1
  let f₁ : PointedMap Γ (Fin (m + 1)) := ⟨e, he⟩
  let f₂ : PointedMap (Fin (m + 1)) Γ := ⟨e.symm, e.symm_apply_eq.mpr he.symm⟩
  have hg₂ : ∀ q ∈ (S : Set Λ), g₂ (g₁ q) = q := fun q hq => by
    change (g.symm (if h : q ∈ S then g ⟨q, h⟩ else 0)).1 = q
    rw [dif_pos (show q ∈ S from hq), Equiv.symm_apply_apply]
  have hresp := TM0.Machine.map_respects M f₁ f₂ g₁ g₂ hS e.symm_apply_apply hg₂
  refine ⟨k, M.map f₁ f₂ g₁ g₂, fun l => ?_⟩
  have hinit : (TM0.init l).q ∈ (S : Set Λ) ∧
      TM0.Cfg.map f₁ g₁ (TM0.init l) = TM0.init (l.map e) := ⟨hdef, TM0.map_init f₁ g₁ l⟩
  refine ⟨fun d hd => ?_, (Turing.tr_eval_dom hresp hinit).mp⟩
  rcases Turing.tr_eval hresp hinit hd with ⟨d', ⟨_, rfl⟩, hd'⟩
  exact ⟨_, hd', rfl⟩

/-- The alphabet: a mark for the end of the tape, and the top of each stack. -/
abbrev Symbol : Type := TM2to1.Γ' K' fun _ => Γ'

/-- A number in the alphabet of Mathlib's machine: its binary digits on the main
    stack. -/
def symbols (n : Nat) : List Symbol := TM2to1.trInit K'.main (trList [n])

/-- What is on the main stack in each symbol. -/
theorem symbols_main (n : Nat) :
    (symbols n).map (fun a => a.2 K'.main) = (trList [n]).reverse.map some := by
  unfold symbols TM2to1.trInit
  dsimp only
  have hne : (trList [n]).reverse ≠ [] := by
    rw [trList]
    exact fun h => by cases List.append_eq_nil_iff.mp (List.reverse_eq_nil_iff.mp h) with
      | intro _ h => cases h
  generalize (trList [n]).reverse = l at hne
  cases l with
  | nil => exact absurd rfl hne
  | cons a l =>
      rw [List.map_cons, List.map_cons, List.tail_cons, List.headI_cons, List.map_map]
      refine congrArg₂ (α := Option Γ') List.cons
        (Function.update_self (β := fun _ => Option Γ') K'.main (some a) fun _ => none)
        (List.map_congr_left fun b _ => ?_)
      exact Function.update_self (β := fun _ => Option Γ') K'.main (some b) fun _ => none

/-- A number has as many symbols as digits, and one more. -/
theorem length_symbols (n : Nat) : (symbols n).length = n.size + 1 := by
  have hpos : ∀ p : PosNum, (trPosNum p).length = p.natSize := fun p => by
    induction p with
    | one => rfl
    | bit0 p ih | bit1 p ih => exact congrArg Nat.succ ih
  have hnum : ∀ p : Num, (trNum p).length = p.natSize := fun p => by
    cases p with
    | zero => rfl
    | pos p => exact hpos p
  have h := congrArg List.length (symbols_main n)
  rw [List.length_map, List.length_map, List.length_reverse, trList, List.length_append] at h
  rw [h, trNat, hnum, Num.natSize_to_nat, Num.to_of_nat]
  rfl

/-- The encoding tells numbers apart. -/
theorem symbols_injective : Function.Injective symbols := by
  have hpos : ∀ p q : PosNum, trPosNum p = trPosNum q → p = q := fun p => by
    induction p with
    | one =>
        intro q h
        cases q with
        | one => rfl
        | bit0 q => cases h
        | bit1 q => cases q <;> cases h
    | bit0 p ih =>
        intro q h
        cases q with
        | one | bit1 q => cases h
        | bit0 q => exact congrArg PosNum.bit0 (ih q (List.cons.inj h).2)
    | bit1 p ih =>
        intro q h
        cases q with
        | one => cases p <;> cases h
        | bit0 q => cases h
        | bit1 q => exact congrArg PosNum.bit1 (ih q (List.cons.inj h).2)
  intro n n' h
  have h1 := (symbols_main n).symm.trans ((congrArg _ h).trans (symbols_main n'))
  have h2 := List.reverse_injective (List.map_injective_iff.mpr (Option.some_injective _) h1)
  rw [trList, trList] at h2
  have h3 : trNum n = trNum n' := (List.append_inj' h2 rfl).1
  have h4 : (n : Num) = n' := by
    generalize (n : Num) = a at h3
    generalize (n' : Num) = b at h3
    cases a with
    | zero =>
        cases b with
        | zero => rfl
        | pos b => cases b <;> cases h3
    | pos a =>
        cases b with
        | zero => cases a <;> cases h3
        | pos b => exact congrArg Num.pos (hpos a b h3)
  rw [← Num.to_of_nat n, h4, Num.to_of_nat]

/-- No symbol of a number is the blank. -/
theorem symbols_ne (n : Nat) : ∀ a ∈ symbols n, a ≠ default := by
  rintro a ha rfl
  have h : (none : Option Γ') ∈ (symbols n).map fun a => a.2 K'.main :=
    List.mem_map.mpr ⟨_, ha, rfl⟩
  rw [symbols_main] at h
  rcases List.mem_map.mp h with ⟨_, _, h⟩
  cases h

/-- The tape that belongs to one stack is the one the machine starts with. -/
theorem trCfg_tape {Λ σ : Type} {q : Option Λ} {v : σ} {l : List Γ'}
    {c : TM1.Cfg Symbol (TM2to1.Λ' K' (fun _ => Γ') Λ σ) σ}
    (h : TM2to1.TrCfg (⟨q, v, K'.elim l [] [] []⟩ : TM2.Cfg (fun _ : K' => Γ') Λ σ) c) :
    c.Tape.right₀ = ListBlank.mk (TM2to1.trInit K'.main l) := by
  letI : Inhabited Λ' := ⟨.ret .halt⟩
  have hinit := TM2to1.trCfg_init (K := K') (Γ := fun _ => Γ') (Λ := Λ') (σ := Option Γ')
    K'.main l
  generalize hc : (TM1.init (TM2to1.trInit K'.main l) :
    TM1.Cfg Symbol (TM2to1.Λ' K' (fun _ => Γ') Λ' (Option Γ')) (Option Γ')) = c₀ at hinit
  have htape : c₀.Tape.right₀ = ListBlank.mk (TM2to1.trInit K'.main l) := by
    rw [← hc]
    exact Tape.mk'_right₀ _ _
  rw [← htape]
  rcases h with ⟨L, hL⟩
  have hinit' : ∀ {c₂ : TM2.Cfg (fun _ : K' => Γ') Λ' (Option Γ')},
      TM2to1.TrCfg c₂ c₀ → c₂.stk = K'.elim l [] [] [] →
        c₀.Tape.right₀ = TM2to1.addBottom L := by
    rintro _ ⟨L', hL'⟩ hstk
    dsimp only at hstk
    subst hstk
    refine (Tape.mk'_right₀ _ _).trans (congrArg TM2to1.addBottom (ListBlank.ext fun i => ?_))
    funext k
    have h1 := congrArg (fun a => ListBlank.nth a i) ((hL' k).trans (hL k).symm)
    dsimp only at h1
    rwa [proj_map_nth, proj_map_nth] at h1
  exact (Tape.mk'_right₀ _ _).trans (hinit' hinit (by
    funext k; cases k <;> rfl)).symm

/-- Every partial recursive function has a machine that computes it on symbols,
    whichever way they are numbered. -/
theorem exists_machine {m : Nat} (e : Symbol ≃ Fin (m + 1)) (he : e default = 0)
    {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ (k : Nat) (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))), ∀ n,
      (∀ v ∈ f n, ∃ d ∈ Turing.eval (TM0.step M) (TM0.init ((symbols n).map e)),
        d.Tape.right₀ = .mk ((symbols v).map e)) ∧
      ((Turing.eval (TM0.step M) (TM0.init ((symbols n).map e))).Dom → (f n).Dom) := by
  rcases ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr (Partrec.nat_iff.mpr hf))
    with ⟨c, hc⟩
  letI : Inhabited Λ' := ⟨trNormal c .halt⟩
  have hsupp := TM1to0.tr_supports _ (TM2to1.tr_supports tr (tr_supports c .halt))
  rcases exists_finite_machine e he _ _ hsupp with ⟨k, M, hM⟩
  refine ⟨k, M, fun n => ?_⟩
  have hinit : (TM2.init K'.main (trList [n]) : TM2.Cfg (fun _ : K' => Γ') Λ' (Option Γ')) =
      init c [n] := congrArg (TM2.Cfg.mk _ _) (by funext k; cases k <;> rfl)
  have h2 := TM2to1.trCfg_init (Λ := Λ') (σ := Option Γ') (Γ := fun _ : K' => Γ')
    K'.main (trList [n])
  rw [hinit] at h2
  have hresp := TM2to1.tr_respects (Γ := fun _ : K' => Γ') tr
  have hresp' := TM1to0.tr_respects (TM2to1.tr (Γ := fun _ : K' => Γ') tr)
  have hcode : c.eval [n] = pure <$> f n := hc ⟨[n], rfl⟩
  have heval := tr_eval c [n]
  rw [hcode] at heval
  refine ⟨fun v hv => ?_, fun h => ?_⟩
  · have hv' : halt [v] ∈ Turing.eval (TM2.step tr) (init c [n]) := by
      rw [heval]
      exact Part.mem_map _ (Part.mem_map _ hv)
    rcases Turing.tr_eval hresp h2 hv' with ⟨c₁, h₁, hc₁⟩
    rcases Turing.tr_eval hresp' rfl hc₁ with ⟨c₀, rfl, hc₀⟩
    rcases (hM (symbols n)).1 _ hc₀ with ⟨d, hd, htape⟩
    refine ⟨d, hd, ?_⟩
    have hright : ∀ T : Tape Symbol, (T.map ⟨e, he⟩).right₀ = T.right₀.map ⟨e, he⟩ :=
      fun T => (ListBlank.map_cons _ _ _).symm
    have ht : c₁.Tape.right₀ = .mk (symbols v) := trCfg_tape h₁
    rw [htape, hright]
    exact (congrArg _ ht).trans (ListBlank.map_mk _ _)
  · have h0 := (Turing.tr_eval_dom hresp'
      (a₁ := (TM1.init (symbols n) : TM1.Cfg Symbol _ _)) rfl).mp ((hM (symbols n)).2 h)
    have h1 := (Turing.tr_eval_dom hresp h2).mp h0
    rw [heval] at h1
    exact h1

end Binary

open Turing Tm

/-- Different lists have different bits. -/
theorem toBits_injective : Function.Injective toBits := by
  have hcons : ∀ a l, toBits (a :: l) = List.replicate a 1 ++ 0 :: toBits l := fun a l => by
    unfold toBits; rw [List.flatMap_cons, List.append_assoc]; rfl
  have hhead : ∀ (a b : Nat) (x y : List Nat),
      List.replicate a 1 ++ 0 :: x = List.replicate b 1 ++ 0 :: y → a = b ∧ x = y := fun a => by
    induction a with
    | zero =>
        intro b x y h
        cases b with
        | zero => exact ⟨rfl, (List.cons.inj h).2⟩
        | succ b => cases h
    | succ a ih =>
        intro b x y h
        cases b with
        | zero => cases h
        | succ b =>
            have h' := ih b x y (List.cons.inj h).2
            exact ⟨congrArg _ h'.1, h'.2⟩
  intro l
  induction l with
  | nil =>
      intro l' h
      cases l' with
      | nil => rfl
      | cons b l' => rw [hcons] at h; cases b <;> cases h
  | cons a l ih =>
      intro l' h
      cases l' with
      | nil => rw [hcons] at h; cases a <;> cases h
      | cons b l' =>
          rw [hcons, hcons] at h
          rcases hhead a b _ _ h with ⟨rfl, h'⟩
          rw [ih h']

/-- The start of a program and of its translation. -/
theorem packed_start {m : Nat} (B : Nat) (l : List (Fin (m + 1))) :
    packed B (start l) = { State.mkEmpty with input := toBits (l.map Fin.val) } :=
  State.ext (Int.mul_zero _) (funext fun _ => if_neg fun h =>
    Nat.not_lt_zero _ (Int.ofNat_lt.mp (Int.lt_of_lt_of_le h.1 h.2))) rfl rfl

/-- For every Turing machine there is a program that is as fast, up to a constant
    factor, on cells of any size. Even one bit is enough. Input and output are lists
    of symbols, each written as ones with a zero after them. The program halts only
    if the machine does. -/
theorem turing_computes_bits {m k : Nat} (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))) :
    ∃ (P : Program) (K : Nat), ∀ cells : Cells, cells.ExactTo 1 →
      ∀ l : List (Fin (m + 1)), (∀ a ∈ l, a ≠ 0) →
        (∀ n d out rest, HaltsIn M n (TM0.init l) d → (∀ a ∈ out, a ≠ 0) →
          d.Tape.right₀ = .mk (out ++ 0 :: rest) →
          ∃ N ≤ K * (n + l.length + out.length + 1), ∃ t,
            RunsIn cells N (P, { State.mkEmpty with input := toBits (l.map Fin.val) }) t ∧
              t.output.reverse = toBits (out.map Fin.val)) ∧
        ∀ N t, RunsIn cells N (P, { State.mkEmpty with input := toBits (l.map Fin.val) }) t →
          ∃ n ≤ N, ∃ d, HaltsIn M n (TM0.init l) d := by
  let B := m + (k + 1)
  rcases turing_computes (exactTo_capped B) (Nat.le_add_right m (k + 1))
    (Nat.le_add_left (k + 1) m) M with ⟨K, hK⟩
  refine ⟨widen B (run M), (10 * B + 20) * K, fun cells hc l hl => ?_⟩
  have hsmall : Small B (start l) := ⟨fun _ => Nat.zero_le B, fun x hx => by
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    exact Nat.le_trans (Nat.le_of_lt_succ a.2) (Nat.le_add_right m (k + 1))⟩
  rw [← packed_start B l]
  refine ⟨fun n d out rest h hout hd => ?_, fun N t h => ?_⟩
  · rcases (hK l hl).1 n d out rest h hout hd with ⟨N, hN, t, ht, ho⟩
    rcases (widen_simulates hc B _ hsmall).1 N t ht with ⟨N', hN', ht'⟩
    refine ⟨N', hN'.trans ?_, _, ht', ?_⟩
    · rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hN
    · change (t.output.flatMap fun n => 0 :: List.replicate n 1).reverse = _
      rw [List.reverse_flatMap, ho]
      refine congrArg (List.flatMap · _) (funext fun n => ?_)
      change (0 :: List.replicate n 1).reverse = _
      rw [List.reverse_cons, List.reverse_replicate]
  · rcases (widen_simulates hc B _ hsmall).2 N t h with ⟨n, hn, u, hu, _⟩
    rcases (hK l hl).2 n u hu with ⟨n', hn', d, hd⟩
    exact ⟨n', hn'.trans hn, d, hd⟩

open PartrecToTM2 Binary in
/-- There is a finite alphabet and one way to write numbers in it, with a symbol for
    each binary digit, in which every partial recursive function has a program as fast
    as a Turing machine: some machine for the function, and a factor `K`, such that
    where the machine takes `s` steps the program takes at most `K` times `s` plus the
    number of digits read and written. The cells can have any size, down to a bit, and
    the program halts only where the function is defined. -/
theorem brainfuck_computes_binary :
    ∃ (m : Nat) (code : Nat → List (Fin (m + 1))), Function.Injective code ∧
      (∀ n, (code n).length = n.size + 1) ∧
      ∀ f : Nat →. Nat, Nat.Partrec f →
        ∃ (k : Nat) (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))) (P : Program) (K : Nat),
          ∀ cells : Cells, cells.ExactTo 1 → ∀ n,
            (∀ v ∈ f n, ∃ s d, HaltsIn M s (TM0.init (code n)) d ∧
              ∃ N ≤ K * (s + n.size + v.size + 1), ∃ t,
                RunsIn cells N
                  (P, { State.mkEmpty with input := toBits ((code n).map Fin.val) }) t ∧
                  t.output.reverse = toBits ((code v).map Fin.val)) ∧
            ((∃ t, RunsToWith cells
              (P, { State.mkEmpty with input := toBits ((code n).map Fin.val) }) t) →
                (f n).Dom) := by
  haveI : Finite K' := Finite.of_injective
    (fun k => match k with | .main => (0 : Fin 4) | .rev => 1 | .aux => 2 | .stack => 3)
    (by intro a b h; cases a <;> cases b <;> first | rfl | cases h)
  haveI : Finite Symbol := inferInstanceAs (Finite (Bool × (K' → Option Γ')))
  rcases exists_numbering Symbol with ⟨m, e, he⟩
  have hne : ∀ n, ∀ a ∈ (symbols n).map e, a ≠ 0 := by
    intro n a ha h0
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    exact symbols_ne n b hb (e.injective (h0.trans he.symm))
  have hlen : ∀ n, ((symbols n).map e).length = n.size + 1 := fun n => by
    rw [List.length_map, length_symbols]
  refine ⟨m, fun n => (symbols n).map e, (List.map_injective_iff.mpr e.injective).comp
    symbols_injective, hlen, fun f hf => ?_⟩
  rcases exists_machine e he hf with ⟨k, M, hM⟩
  rcases turing_computes_bits M with ⟨P, K, hK⟩
  refine ⟨k, M, P, 3 * K, fun cells hc n => ⟨fun v hv => ?_, fun ⟨t, ht⟩ => ?_⟩⟩
  · rcases (hM n).1 v hv with ⟨d, hd, htape⟩
    rcases (haltsIn_iff M).mpr hd with ⟨s, hs⟩
    refine ⟨s, d, hs, ?_⟩
    rcases (hK cells hc _ (hne n)).1 s d _ [] hs (hne v)
      (htape.trans (Quotient.sound' (.inl ⟨1, rfl⟩))) with ⟨N, hN, t, ht⟩
    refine ⟨N, hN.trans ?_, t, ht⟩
    rw [hlen, hlen, Nat.mul_comm 3 K, Nat.mul_assoc]
    exact Nat.mul_le_mul_left K (by omega)
  · rcases runsIn_iff.mp ht with ⟨N, hN⟩
    rcases (hK cells hc _ (hne n)).2 N t hN with ⟨s, _, d, hd⟩
    exact (hM n).2 (Part.dom_iff_mem.mpr ⟨d, (haltsIn_iff M).mp ⟨s, hd⟩⟩)

end LeanBF
