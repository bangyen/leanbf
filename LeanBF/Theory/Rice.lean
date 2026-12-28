/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Computability
import LeanBF.Theory.Row

/-!
# Rice's Theorem for Brainfuck

No interesting question about what a program computes can be decided. If a
property of partial functions holds for the functions of some programs and not
of others, then no algorithm tells from a program which it is
(`brainfuck_rice`). In particular none tells whether two programs compute the
same function (`equivalence_undecidable`).

`Theory.Undecidable` shows that some program computes each function. Here that
program has to be found by an algorithm, from a code for the function
(`exists_computable_compiler`). One universal program does nearly all the work:
the program for code `c` reads `n`, works out `(2 * n + 1) * 2 ^ c`, and hands
that over. Only the number of doublings depends on `c`.

## Main definitions

* `progFun`: The partial function a program computes.
* `doubleCell`: Double the current cell, using the next one.
* `scaleCell`: Turn `n` into `(2 * n + 1) * 2 ^ k`.
* `loadScaled`: `loadPower`, with `scaleCell` applied to what was read.
* `halfTimes`: Halve a number some number of times.
* `evalScaled`: Run the code that a scaled number holds.

## Theorems

* `mem_progFun`: The values of `progFun`.
* `progFun_eq`: A program that computes a function has it as its function.
* `progFun_partrec`: Every program's function is partial recursive.
* `bigStep_doubleCell`: What `doubleCell` does.
* `bigStep_scaleCell`: What `scaleCell` does.
* `runsTo_loadScaled`: What the scaled loader leaves.
* `halfTimes_scale`: Halving undoes doubling.
* `halfTimes_primrec`: Halving is primitive recursive.
* `evalScaled_scale`: `evalScaled` finds the code and the argument.
* `evalScaled_partrec`: `evalScaled` is partial recursive.
* `computesFun_of_load`: Loading, running and printing compute a function.
* `exists_computable_compiler`: Codes become programs by an algorithm.
* `brainfuck_rice`: Rice's theorem for Brainfuck.
* `equivalence_undecidable`: Whether two programs agree is undecidable.
-/

namespace LeanBF

open Nat.Partrec (Code)

/-- The partial function a program computes: from a blank tape with `n` as its
    only input, the one number it outputs, if it halts having written just
    one. -/
def progFun (B : Program) : Nat →. Nat := fun n =>
  (evalProg B [n]).bind fun out => (singletonVal out : Part Nat)

/-- The values of `progFun`. -/
theorem mem_progFun (B : Program) (n x : Nat) :
    x ∈ progFun B n ↔
      ∃ t, RunsTo (B, { State.mkEmpty with input := [n] }) t ∧ t.output = [x] := by
  unfold progFun
  rw [← mem_evalProg_iff, Part.mem_bind_iff]
  constructor
  · rintro ⟨out, hout, hx⟩
    rw [← (singletonVal_eq_some_iff out x).mp (Part.mem_ofOption.mp hx)]
    exact hout
  · exact fun hout =>
      ⟨[x], hout, Part.mem_ofOption.mpr ((singletonVal_eq_some_iff [x] x).mpr rfl)⟩

/-- A program that computes `f` has `f` as its function. -/
theorem progFun_eq {B : Program} {f : Nat →. Nat} (h : ComputesFun B f) : progFun B = f :=
  funext fun n => Part.ext fun x => (mem_progFun B n x).trans ((h n).2 x)

/-- Every program's function is partial recursive. -/
theorem progFun_partrec (B : Program) : Nat.Partrec (progFun B) :=
  partrec_of_outputs B _ fun n x => (mem_progFun B n x).symm

/-- Double the current cell, using the next one, which starts and ends at
    zero. -/
def doubleCell : Program := doubleLoop ++ ([.inc_ptr] ++ (moveTo (-1) ++ [.dec_ptr]))

/-- Turn `n` in the current cell into `(2 * n + 1) * 2 ^ k`. -/
def scaleCell (k : Nat) : Program :=
  doubleCell ++ ([.inc_val] ++ (doubleCell ++ ·)^[k] [])

/-- The loader, with `scaleCell` applied to the number it reads. -/
def loadScaled (k : Nat) : Program :=
  [.inc_val, .inc_ptr, .inc_ptr, .inc_val, .inc_ptr, .inc_ptr, .read] ++ (scaleCell k ++
    (powerLoop ++ [.dec_ptr, .dec_ptr, .dec_ptr, .dec_ptr]))

section Scale

variable (left : Int → Nat) (base : Int) (i o : List Nat)

/-- `doubleCell` doubles the current cell. -/
theorem bigStep_doubleCell (n : Nat) :
    BigStep .unbounded doubleCell ⟨base + (0 : Nat), row left base [n, 0], i, o⟩
      ⟨base + (0 : Nat), row left base [2 * n, 0], i, o⟩ := by
  have hloop := row_countLoop (cells := .unbounded) (left := left) (base := base)
    (body := [.dec_val, .inc_ptr, .inc_val, .inc_val, .dec_ptr]) i o 0
    (fun m => [m, 2 * (n - m)]) rfl n fun m hm => by
      refine ⟨Nat.succ_ne_zero m, bigStep_append (p := [.dec_val]) (row_dec
        (l := [m + 1, 2 * (n - (m + 1))]) (n := 0) (x := m) i o (Nat.succ_pos 1) rfl) <|
        bigStep_append (p := [.inc_ptr]) (row_go i o 0 1 (a := 0) (b := 1) rfl) <|
        bigStep_append (p := [.inc_val]) (row_inc (l := [m, 2 * (n - (m + 1))]) (n := 1) i o
          (Nat.lt_succ_self 1) rfl) <|
        bigStep_append (p := [.inc_val]) (row_inc (l := [m, 2 * (n - (m + 1)) + 1]) (n := 1)
          (x := 2 * (n - m)) i o (Nat.lt_succ_self 1)
          (show 2 * (n - (m + 1)) + 1 + 1 = 2 * (n - m) by omega))
          (row_go i o 1 0 (a := 1) (b := 0) rfl)⟩
  change BigStep _ _ ⟨base + (0 : Nat), row left base [n, 2 * (n - n)], i, o⟩
    ⟨base + (0 : Nat), row left base [0, 2 * n], i, o⟩ at hloop
  rw [Nat.sub_self] at hloop
  exact bigStep_append hloop <|
    bigStep_append (row_go i o 0 1 (a := 0) (b := 1) rfl) <|
    bigStep_append (row_moveTo (l := [0, 2 * n]) (n := 1) (m := 0) (x := 2 * n) i o rfl
      Nat.one_ne_zero (Nat.lt_succ_self 1) (Nat.succ_pos 1)
      ((exactTo_unbounded (2 * n)).countsDown (Nat.le_refl _))
      (((exactTo_unbounded (2 * n)).iterate_incr 0 (2 * n) (by omega)).trans (Nat.zero_add _)))
      (row_go i o 1 0 (a := 1) (b := 0) rfl)

/-- `scaleCell k` turns `n` into `(2 * n + 1) * 2 ^ k`. -/
theorem bigStep_scaleCell (k n : Nat) :
    BigStep .unbounded (scaleCell k) ⟨base + (0 : Nat), row left base [n, 0], i, o⟩
      ⟨base + (0 : Nat), row left base [(2 * n + 1) * 2 ^ k, 0], i, o⟩ := by
  refine bigStep_append (bigStep_doubleCell left base i o n) <|
    bigStep_append (row_inc (l := [2 * n, 0]) (n := 0) i o (Nat.succ_pos 1) rfl) ?_
  change BigStep _ _ ⟨base + (0 : Nat), row left base [2 * n + 1, 0], i, o⟩ _
  generalize 2 * n + 1 = v
  induction k generalizing v with
  | zero => rw [Nat.pow_zero, Nat.mul_one]; exact .nil _
  | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm v 2]
      exact bigStep_append (bigStep_doubleCell left base i o v) (ih (2 * v))

end Scale

/-- From a blank tape with input `n`, the scaled loader leaves two to the power
    `(2 * n + 1) * 2 ^ k`, ready for the compiled machine. -/
theorem runsTo_loadScaled (k n : Nat) :
    RunsTo (loadScaled k, { State.mkEmpty with input := [n] })
      (simState { pc := 0, c1 := 2 ^ ((2 * n + 1) * 2 ^ k), c2 := 0 }) := by
  have hstate : ∀ x, (⟨4 + (0 : Nat), row (workState flagState 4 1 0 0).tape 4 [x, 0], [], []⟩ :
      State) = workState flagState 4 1 0 x := by
    intro x
    refine State.ext rfl (funext fun j => ?_) rfl rfl
    rw [show [x, 0] = [x] ++ [0] from rfl, row_append_zero, row_shift]
    unfold row
    change (if j < 4 + 1 then Function.update (workState flagState 4 1 0 0).tape 4 x j else 0) = _
    rw [Function.update_apply]
    have hflag : 4 < j → flagState.tape j = 0 := fun h => by
      change (if j = 0 then 1 else if j = 1 then 0 else if j = 2 then 0 else
        if j = 3 then 0 else 0) = 0
      rw [if_neg (by omega), ite_self, ite_self, ite_self]
    change (if j < 4 + 1 then if j = 4 then x else if j = 2 then 1 else if j = 3 then 0
      else if j = 4 then 0 else flagState.tape j else 0) = if j = 2 then 1 else
        if j = 3 then 0 else if j = 4 then x else flagState.tape j
    split_ifs <;> first | rfl | omega
  have hscale := bigStep_scaleCell (workState flagState 4 1 0 0).tape 4 [] [] k n
  rw [hstate, hstate] at hscale
  exact RunsTo_append _ _ _ (runsTo_loadStart n) <|
    RunsTo_append _ _ _ ((runsToWith_unbounded_iff _ _).mp (bigStep_iff_runsToWith.mp hscale)) <|
    RunsTo_append _ _ _ (runsTo_powerLoop flagState 1 _) (runsTo_loadEnd _)

/-- Halve `m` `k` times, rounding down. -/
def halfTimes (m k : Nat) : Nat := (· / 2)^[k] m

/-- Halving undoes doubling. -/
theorem halfTimes_scale (w : Nat) : ∀ j k, halfTimes (w * 2 ^ (j + k)) k = w * 2 ^ j
  | _, 0 => rfl
  | j, k + 1 => by
      unfold halfTimes
      rw [Function.iterate_succ_apply, show w * 2 ^ (j + (k + 1)) / 2 = w * 2 ^ (j + k) by
        rw [← Nat.add_assoc, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega)]]
      exact halfTimes_scale w j k

/-- Halving is primitive recursive. -/
theorem halfTimes_primrec : Primrec₂ halfTimes :=
  Primrec.nat_iterate Primrec.snd Primrec.fst
    ((Primrec.nat_div.comp Primrec.id (Primrec.const 2)).comp Primrec.snd).to₂

/-- Split `m` as `(2 * n + 1) * 2 ^ c`, and run code `c` on `n`. -/
def evalScaled : Nat →. Nat := fun m =>
  (Nat.rfind fun c => Part.some (decide (halfTimes m c % 2 = 1))).bind fun c =>
    Code.eval (Denumerable.ofNat Code c) (halfTimes m c / 2)

/-- `evalScaled` finds the code and the argument. -/
theorem evalScaled_scale (c n : Nat) :
    evalScaled ((2 * n + 1) * 2 ^ c) = Code.eval (Denumerable.ofNat Code c) n := by
  have hodd : halfTimes ((2 * n + 1) * 2 ^ c) c = 2 * n + 1 := by
    have h := halfTimes_scale (2 * n + 1) 0 c
    rwa [Nat.zero_add, Nat.pow_zero, Nat.mul_one] at h
  have hfind : c ∈ Nat.rfind fun k =>
      Part.some (decide (halfTimes ((2 * n + 1) * 2 ^ c) k % 2 = 1)) := by
    refine Nat.mem_rfind.mpr ⟨?_, fun {k} hk => ?_⟩
    · rw [hodd, decide_eq_true (by omega)]
      exact Part.mem_some true
    · rcases Nat.exists_eq_add_of_lt hk with ⟨j, rfl⟩
      rw [show k + j + 1 = j + 1 + k by omega, halfTimes_scale, Nat.pow_succ, ← Nat.mul_assoc,
        decide_eq_false (by omega)]
      exact Part.mem_some false
  unfold evalScaled
  rw [Part.eq_some_iff.mpr hfind, Part.bind_some, hodd, show (2 * n + 1) / 2 = n by omega]

/-- `evalScaled` is partial recursive. -/
theorem evalScaled_partrec : Nat.Partrec evalScaled := by
  have hodd : Computable₂ fun m c : Nat => decide (halfTimes m c % 2 = 1) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp halfTimes_primrec (Primrec.const 2))
      (Primrec.const 1)).decide.to_comp
  have hrun : Partrec₂ fun m c : Nat =>
      Code.eval (Denumerable.ofNat Code c) (halfTimes m c / 2) :=
    Code.eval_part.comp ((Computable.ofNat Code).comp Computable.snd)
      (Primrec.nat_div.comp halfTimes_primrec (Primrec.const 2)).to_comp
  exact Partrec.nat_iff.mp ((Partrec.rfind hodd.partrec₂).bind hrun)

/-- A prefix that loads `g n` for the input `n`, then a program for `f` from
    tape to tape, then the printer, compute `f` after `g`. -/
theorem computesFun_of_load {A B : Program} {f : Nat →. Nat} {g : Nat → Nat}
    (hA : ∀ n, RunsTo (A, { State.mkEmpty with input := [n] })
      (simState { pc := 0, c1 := 2 ^ g n, c2 := 0 }))
    (hB : ∀ m, (halts B (simState { pc := 0, c1 := 2 ^ m, c2 := 0 }) ↔ (f m).Dom) ∧
      ∀ x ∈ f m, ∃ t, RunsTo (B, simState { pc := 0, c1 := 2 ^ m, c2 := 0 }) t ∧
        HaltsWith { pc := 0, c1 := 2 ^ x, c2 := 0 } t ∧ t.output = []) :
    ComputesFun (A ++ (B ++ printLog)) fun n => f (g n) := by
  intro n
  have hprint : ∀ x ∈ f (g n), ∃ t,
      RunsTo (A ++ (B ++ printLog), { State.mkEmpty with input := [n] }) t ∧ t.output = [x] := by
    intro x hx
    rcases (hB (g n)).2 x hx with ⟨t, ht, ⟨hptr, _, h2, h3⟩, hout⟩
    exact ⟨_, RunsTo_append _ _ _ (hA n)
      (RunsTo_append printLog t _ ht (runsTo_printLog t x hptr h2 h3)), congrArg (x :: ·) hout⟩
  have hdom : ∀ t, RunsTo (A ++ (B ++ printLog), { State.mkEmpty with input := [n] }) t →
      (f (g n)).Dom := by
    intro t ht
    rcases runsTo_append_factor _ t ht A (B ++ printLog) _ rfl with ⟨u, hu, hrest⟩
    rw [runsTo_deterministic _ _ _ hu (hA n)] at hrest
    rcases runsTo_append_factor _ t hrest B printLog _ rfl with ⟨v, hv, _⟩
    exact (hB (g n)).1.mp ((halts_iff_exists_runsTo B _).mpr ⟨v, hv⟩)
  refine ⟨(halts_iff_exists_runsTo _ _).trans ⟨fun ⟨t, ht⟩ => hdom t ht, fun hd => ?_⟩,
    fun x => ⟨fun ⟨t, ht, hout⟩ => ?_, hprint x⟩⟩
  · rcases Part.dom_iff_mem.mp hd with ⟨x, hx⟩
    rcases hprint x hx with ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  · rcases Part.dom_iff_mem.mp (hdom t ht) with ⟨y, hy⟩
    rcases hprint y hy with ⟨u, hu, huout⟩
    rw [runsTo_deterministic _ _ _ ht hu, huout] at hout
    rw [← List.singleton_inj.mp hout]
    exact hy

/-- An algorithm turns any code for a partial recursive function into a
    Brainfuck program that computes the function. -/
theorem exists_computable_compiler :
    ∃ compiler : Code → Program, Computable compiler ∧
      ∀ c, ComputesFun (compiler c) (Code.eval c) := by
  rcases brainfuck_computes_tape evalScaled_partrec with ⟨B, _, hB⟩
  refine ⟨fun c => loadScaled (Encodable.encode c) ++ (B ++ printLog), ?_, fun c => ?_⟩
  · have happ : ∀ {g : Nat → Program} (p : Program), Primrec g → Primrec fun k => p ++ g k :=
      fun p hg => Primrec.list_append.comp (Primrec.const p) hg
    have hcopies : Primrec fun k : Nat => (doubleCell ++ ·)^[k] ([] : Program) :=
      Primrec.nat_iterate Primrec.id (Primrec.const [])
        (Primrec.list_append.comp (Primrec.const doubleCell) Primrec.snd).to₂
    have hscale : Primrec scaleCell := happ _ (happ _ hcopies)
    have hload : Primrec loadScaled :=
      happ _ (Primrec.list_append.comp hscale (Primrec.const _))
    exact ((Primrec.list_append.comp hload (Primrec.const _)).comp Primrec.encode).to_comp
  · have h := computesFun_of_load (g := fun n => (2 * n + 1) * 2 ^ Encodable.encode c)
      (runsTo_loadScaled (Encodable.encode c)) hB
    have hfun : (fun n => evalScaled ((2 * n + 1) * 2 ^ Encodable.encode c)) = Code.eval c :=
      funext fun n => by rw [evalScaled_scale, Denumerable.ofNat_encode]
    change ComputesFun _ fun n => evalScaled ((2 * n + 1) * 2 ^ Encodable.encode c) at h
    rwa [hfun] at h

/-- Rice's theorem for Brainfuck. If some algorithm decides from a program
    whether the function it computes lies in `C`, then `C` contains either
    every partial recursive function or none. -/
theorem brainfuck_rice (C : Set (Nat →. Nat))
    (h : ComputablePred fun B : Program => progFun B ∈ C) {f g : Nat →. Nat}
    (hf : Nat.Partrec f) (hg : Nat.Partrec g) (hfC : f ∈ C) : g ∈ C := by
  rcases exists_computable_compiler with ⟨compiler, hcomp, hcompiler⟩
  rcases h with ⟨hdec, hdecide⟩
  refine ComputablePred.rice C ?_ hf hg hfC
  refine ComputablePred.of_eq ⟨fun c => hdec (compiler c), hdecide.comp hcomp⟩ fun c => ?_
  change progFun (compiler c) ∈ C ↔ _
  rw [progFun_eq (hcompiler c)]

/-- No algorithm decides whether two programs compute the same function, even
    when one of the two is fixed. -/
theorem equivalence_undecidable (A : Program) :
    ¬ ComputablePred fun B : Program => progFun B = progFun A := by
  intro h
  have hall : ∀ g : Nat →. Nat, Nat.Partrec g → g = progFun A := fun g hg =>
    brainfuck_rice {f | f = progFun A} h (progFun_partrec A) hg rfl
  -- The nowhere defined function and the zero function would be the same.
  have hsame := (hall _ Nat.Partrec.none).trans
    (hall _ (Nat.Partrec.of_primrec Nat.Primrec.zero)).symm
  have hdom := congrArg (fun f : Nat →. Nat => (f 0).Dom) hsame
  change False = True at hdom
  exact hdom.symm.mp trivial

end LeanBF
