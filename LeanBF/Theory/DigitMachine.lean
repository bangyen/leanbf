/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Decimal
import Mathlib.Computability.Halting

/-!
# One Function for Reading, Computing and Printing

The compiled machine of `Theory.Unary` works on `2 ^ s`, and the only cheap
things to do to it from outside are to double it, which adds one to `s`, and to
count it modulo a small number. `stepFun f` is a function on `s` for which that
is enough to read a number in decimal, apply `f`, and write the result in
decimal.

The last two digits of `s` in base `40`, so to speak, say what to do:

* `40 * v + d`, for a digit `d`: go to `40 * (10 * v + d)`. Doubling `d` times
  between calls reads the next digit.
* `40 * v + 10`: apply `f` to `v`, and pack the digits of the result into one
  number `q`, ready to print. Go to `showState q`.
* `40 * q + 20` and up: go to `showState q`.

`showState q` announces the first digit of `q` and keeps the rest. The digit
can be seen from outside because `2` is a primitive root modulo `13`: the
remainder of `2 ^ showState q` is the digit plus one, or `12` when there are
none left.

## Main definitions

* `packDigits`: The digits of a number as one number, first digit on top.
* `showKey`: The exponent that announces a digit.
* `showState`: Announce the first digit, and keep the rest.
* `stepFun`: The function the machine computes.
* `digitStep`: Split the last digit off a number.
* `digitsVal`: The number that a row of characters stands for.

## Theorems

* `packDigits_append`: Packing one more digit.
* `showState_mod`: The remainder that announces a digit.
* `showState_div`: What is left after announcing it.
* `stepFun_read`: Reading a digit.
* `stepFun_apply`: Applying the function.
* `stepFun_dom`: It is defined only where the function is.
* `stepFun_show`: Moving on to the next digit.
* `iterate_digitStep`: Repeating `digitStep` gives all the digits.
* `decimalDigits_primrec`: Taking digits is primitive recursive.
* `decimalText_primrec`: So is writing a number in decimal.
* `digitsVal_text`: Reading a number back.
* `digitsVal_primrec`: That is primitive recursive too.
* `showState_primrec`: So is `showState`.
* `stepFun_partrec`: `stepFun` keeps a function partial recursive.
-/

namespace LeanBF

/-- Digits, last first, packed into one number with the first digit on top.
    A digit `d` is stored as `d + 1`, so that `0` means none are left. -/
def packDigits (ds : List Nat) : Nat := ds.foldl (fun q d => 11 * q + (d + 1)) 0

/-- The exponent `k` for which `2 ^ k` leaves `r` modulo `13`, for `r` up to
    `10`, and `12` for `r = 0`. -/
def showKey (r : Nat) : Nat := [6, 0, 1, 4, 2, 9, 5, 11, 3, 8, 10].getD r 0

/-- Announce the digit on top of `q`, and keep the others. -/
def showState (q : Nat) : Nat :=
  40 * (q / 11) + 20 + (showKey (q % 11) + 11 * (40 * (q / 11) + 20)) % 12

/-- Read a digit, apply `f`, or move on to the next digit to print. -/
def stepFun (f : Nat →. Nat) : Nat →. Nat := fun s =>
  (if s % 40 = 10 then f (s / 40) else Part.some 0).map fun y =>
    if s % 40 < 10 then 40 * (10 * (s / 40) + s % 40)
    else if s % 40 = 10 then showState (packDigits (decimalDigits y))
    else showState (s / 40)

/-- Packing one more digit puts it on top. -/
theorem packDigits_append (ds : List Nat) (d : Nat) :
    packDigits (ds ++ [d]) = 11 * packDigits ds + (d + 1) :=
  List.foldl_append

/-- The remainder of `2 ^ showState q` is the digit on top of `q` plus one, or
    `12` if there is none. -/
theorem showState_mod (q : Nat) :
    2 ^ showState q % 13 = if q % 11 = 0 then 12 else q % 11 := by
  have hexp : ∃ a, showState q = 12 * a + showKey (q % 11) := by
    have hkey : ∀ r < 11, showKey r < 12 := by decide
    have := hkey (q % 11) (Nat.mod_lt _ (by omega))
    refine ⟨(showState q - showKey (q % 11)) / 12, ?_⟩
    unfold showState
    omega
  have hpow : ∀ a, 2 ^ (12 * a) % 13 = 1 := fun a => by
    rw [Nat.pow_mul, Nat.pow_mod, show 2 ^ 12 % 13 = 1 from rfl, Nat.one_pow]
  rcases hexp with ⟨a, ha⟩
  rw [ha, Nat.pow_add, Nat.mul_mod, hpow, Nat.one_mul, Nat.mod_mod]
  have hall : ∀ r < 11, 2 ^ showKey r % 13 = if r = 0 then 12 else r := by decide
  exact hall _ (Nat.mod_lt _ (by omega))

/-- What `showState q` keeps, and that it asks for the next digit. -/
theorem showState_div (q : Nat) :
    showState q / 40 = q / 11 ∧ 20 ≤ showState q % 40 := by
  unfold showState
  omega

section Step

variable (f : Nat →. Nat)

/-- Reading a digit. -/
theorem stepFun_read (v : Nat) {d : Nat} (hd : d < 10) :
    40 * (10 * v + d) ∈ stepFun f (40 * v + d) := by
  refine Part.mem_map_iff _ |>.mpr ⟨0, ?_, ?_⟩
  · rw [if_neg (by omega)]
    exact Part.mem_some 0
  · rw [if_pos (by omega), show (40 * v + d) / 40 = v by omega,
      show (40 * v + d) % 40 = d by omega]

/-- Applying the function. -/
theorem stepFun_apply (v x : Nat) (h : x ∈ f v) :
    showState (packDigits (decimalDigits x)) ∈ stepFun f (40 * v + 10) := by
  refine Part.mem_map_iff _ |>.mpr ⟨x, ?_, ?_⟩
  · rwa [if_pos (by omega), show (40 * v + 10) / 40 = v by omega]
  · rw [if_neg (by omega), if_pos (by omega)]

/-- `stepFun f` is defined there only if `f` is. -/
theorem stepFun_dom {v : Nat} (h : (stepFun f (40 * v + 10)).Dom) : (f v).Dom := by
  change Part.Dom (if _ then _ else _) at h
  rwa [if_pos (by omega), show (40 * v + 10) / 40 = v by omega] at h

/-- Moving on to the next digit. -/
theorem stepFun_show (q : Nat) : showState (q / 11) ∈ stepFun f (showState q) := by
  rcases showState_div q with ⟨hdiv, hmod⟩
  refine Part.mem_map_iff _ |>.mpr ⟨0, ?_, ?_⟩
  · rw [if_neg (by omega)]
    exact Part.mem_some 0
  · rw [if_neg (by omega), if_neg (by omega), hdiv]

end Step

/-- Split the last digit off a number, and put it after those found so far. -/
def digitStep (a : Nat × List Nat) : Nat × List Nat :=
  if a.1 = 0 then a else (a.1 / 10, a.2 ++ [a.1 % 10])

/-- Enough repetitions of `digitStep` give all the digits. -/
theorem iterate_digitStep : ∀ (k n : Nat) (l : List Nat), n ≠ 0 → n ≤ k →
    digitStep^[k] (n, l) = (0, l ++ decimalDigits n)
  | 0, n, _, h0, h => absurd (Nat.le_zero.mp h) h0
  | k + 1, n, l, h0, h => by
      have hstep : digitStep (n, l) = (n / 10, l ++ [n % 10]) := if_neg h0
      rw [Function.iterate_succ_apply, hstep, decimalDigits]
      by_cases hn : n / 10 = 0
      · rw [dif_pos hn, hn]
        exact Function.iterate_fixed
          (show digitStep (0, l ++ [n % 10]) = (0, l ++ [n % 10]) from if_pos rfl) k
      · rw [dif_neg hn, iterate_digitStep k (n / 10) _ hn (by omega), List.append_assoc]
        rfl

/-- Taking the digits of a number is primitive recursive. -/
theorem decimalDigits_primrec : Primrec decimalDigits := by
  have hdiv : Primrec fun a : Nat × List Nat => a.1 / 10 :=
    Primrec.nat_div.comp Primrec.fst (Primrec.const 10)
  have hmod : Primrec fun a : Nat × List Nat => [a.1 % 10] :=
    Primrec.list_cons.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 10))
      (Primrec.const [])
  have hstep : Primrec digitStep :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.id
      (hdiv.pair (Primrec.list_append.comp Primrec.snd hmod))
  have hrun : Primrec fun n : Nat => (digitStep^[n] (n, [])).2 :=
    Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.id.pair (Primrec.const []))
      (hstep.comp Primrec.snd).to₂)
  refine (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const [0]) hrun).of_eq fun n => ?_
  change (if n = 0 then [0] else (digitStep^[n] (n, [])).2) = _
  by_cases h : n = 0
  · rw [if_pos h, h, decimalDigits]
    rfl
  · rw [if_neg h, iterate_digitStep n n [] h (Nat.le_refl n)]
    rfl

/-- Writing a number in decimal is primitive recursive. -/
theorem decimalText_primrec : Primrec decimalText :=
  (Primrec.list_reverse.comp (Primrec.list_map decimalDigits_primrec
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 48)).to₂)).of_eq fun n =>
      (decimalText_eq n).symm

/-- The number that characters stand for, given last character first, as a
    program's output is. -/
def digitsVal (out : List Nat) : Nat := out.foldr (fun c v => (c - 48) + 10 * v) 0

/-- Reading back the text of a number gives the number. -/
theorem digitsVal_text (n : Nat) : digitsVal (decimalText n).reverse = n := by
  rw [decimalText_eq, List.reverse_reverse]
  unfold digitsVal
  rw [List.foldr_map]
  refine Eq.trans ?_ (decimalDigits_value n)
  exact congrArg (fun g => List.foldr g 0 (decimalDigits n))
    (funext fun d => funext fun v => by rw [Nat.add_sub_cancel])

/-- Reading a number back is primitive recursive. -/
theorem digitsVal_primrec : Primrec digitsVal :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp
      (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 48))
      (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.snd.comp Primrec.snd))).to₂

/-- `showState` is primitive recursive. -/
theorem showState_primrec : Primrec showState := by
  have hrest : Primrec fun q : Nat => 40 * (q / 11) + 20 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 40)
      (Primrec.nat_div.comp Primrec.id (Primrec.const 11))) (Primrec.const 20)
  have hkey : Primrec fun q : Nat => showKey (q % 11) :=
    (Primrec.list_getD 0).comp (Primrec.const _)
      (Primrec.nat_mod.comp Primrec.id (Primrec.const 11))
  exact Primrec.nat_add.comp hrest (Primrec.nat_mod.comp
    (Primrec.nat_add.comp hkey (Primrec.nat_mul.comp (Primrec.const 11) hrest))
    (Primrec.const 12))

/-- If `f` is partial recursive then so is `stepFun f`. -/
theorem stepFun_partrec {f : Nat →. Nat} (hf : Nat.Partrec f) : Nat.Partrec (stepFun f) := by
  have hq : Primrec fun s : Nat => s / 40 := Primrec.nat_div.comp Primrec.id (Primrec.const 40)
  have hr : Primrec fun s : Nat => s % 40 := Primrec.nat_mod.comp Primrec.id (Primrec.const 40)
  have hpack : Primrec packDigits :=
    Primrec.list_foldl Primrec.id (Primrec.const 0)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 11) (Primrec.fst.comp Primrec.snd))
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))).to₂
  have hfirst : Partrec fun s : Nat => if s % 40 = 10 then f (s / 40) else Part.some 0 := by
    have hcond : Computable fun s : Nat => decide (s % 40 = 10) :=
      (Primrec.eq.comp hr (Primrec.const 10)).decide.to_comp
    refine (Partrec.cond hcond ((Partrec.nat_iff.mpr hf).comp hq.to_comp)
      (Computable.const 0).partrec).of_eq fun s => ?_
    exact Bool.cond_decide _ _ _
  have hlast : Primrec₂ fun s y : Nat =>
      if s % 40 < 10 then 40 * (10 * (s / 40) + s % 40)
      else if s % 40 = 10 then showState (packDigits (decimalDigits y))
      else showState (s / 40) := by
    have hq' := hq.comp (Primrec.fst (α := Nat) (β := Nat))
    have hr' := hr.comp (Primrec.fst (α := Nat) (β := Nat))
    exact Primrec.ite (Primrec.nat_lt.comp hr' (Primrec.const 10))
      (Primrec.nat_mul.comp (Primrec.const 40)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 10) hq') hr'))
      (Primrec.ite (Primrec.eq.comp hr' (Primrec.const 10))
        (showState_primrec.comp (hpack.comp (decimalDigits_primrec.comp Primrec.snd)))
        (showState_primrec.comp hq'))
  exact Partrec.nat_iff.mp (hfirst.map hlast.to_comp)

end LeanBF
