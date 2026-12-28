/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.TuringCompiler
import LeanBF.Theory.Steps
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod

/-!
# Turing Machines at Constant Cost

`Tm.compile` runs a Turing machine step for step: every step of the machine takes
at most `K` steps of the program, where `K` depends on the machine and not on what
is on the tape (`turing_simulated`). So a program can be as fast as a Turing
machine, up to a constant factor. The cells need not hold more than the number of
symbols or states, so bytes do for any machine with at most `255` states.

## Main definitions

* `squares`: The symbols of a tape, laid out in blocks.
* `layout`: The tape of the program for a state and a tape of the machine.
* `after`: The tape of the program after a step.
* `bare`: The tape while an instruction is carried out.
* `HaltsIn`: The machine halts after a number of steps.

## Theorems

* `squares_write`: Writing a symbol.
* `squares_right`: Moving right.
* `squares_left`: Moving left.
* `squares_head`: The symbol under the head.
* `haltsIn_iff`: Halting with and without the count.
* `uniform_dispatch`: Running one of many cases.
* `uniform_jump_zero`: Staying.
* `uniform_jump_one`: Moving to another block.
* `uniform_settle`: Storing the symbol, moving and storing the state.
* `uniform_put`: Adding to an empty cell.
* `uniform_act`: Carrying out an instruction.
* `uniform_body`: One step for a given state and symbol.
* `body_takes`: One step of the machine takes a bounded number of steps.
* `after_eq`: What the tape holds after a step.
* `compile_takes`: The loop follows the machine until it halts.
* `halts_of_compile`: If the program stops, so does the machine.
* `turing_simulated`: The program follows the machine at constant cost.
-/

namespace LeanBF

open Function (update)

namespace Tm

open Turing Compiler Unary

variable {m k : Nat}

/-- The symbols of a tape, laid out in blocks of seven cells. -/
def squares (T : Tape (Fin (m + 1))) : Int → Nat :=
  fun j => if j % 7 = 1 then T.nth (j / 7) else 0

/-- The tape of the program for a state and a tape of the machine. No state means
    that the machine has halted. -/
def layout (q : Option (Fin (k + 1))) (T : Tape (Fin (m + 1))) : Int → Nat :=
  update (squares T) 0 (q.elim 0 fun q => q + 1)

/-- Writing a symbol. -/
theorem squares_write (T : Tape (Fin (m + 1))) (b : Fin (m + 1)) :
    squares (T.write b) = update (squares T) 1 b := funext fun j => by
  unfold squares
  rw [Function.update_apply, Tape.write_nth]
  by_cases hj : j = 1
  · rw [if_pos hj, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg hj]
    by_cases h7 : j % 7 = 1
    · rw [if_pos h7, if_pos h7, if_neg (by omega)]
    · rw [if_neg h7, if_neg h7]

/-- Moving right. -/
theorem squares_right (T : Tape (Fin (m + 1))) :
    squares (T.move .right) = view 7 (squares T) := funext fun j => by
  unfold squares view
  dsimp only
  rw [Tape.move_right_nth, show (j + 7) % 7 = j % 7 by omega, show (j + 7) / 7 = j / 7 + 1 by omega]

/-- Moving left. -/
theorem squares_left (T : Tape (Fin (m + 1))) :
    squares (T.move .left) = view (-7) (squares T) := funext fun j => by
  unfold squares view
  dsimp only
  rw [Tape.move_left_nth, show (j + -7) % 7 = j % 7 by omega,
    show (j + -7) / 7 = j / 7 - 1 by omega]

/-- The symbol under the head. -/
theorem squares_head (T : Tape (Fin (m + 1))) :
    squares T = update (squares T) 1 T.head :=
  (Function.update_eq_self_iff.mpr (by
    unfold squares
    rw [if_pos (by decide), show (1 : Int) / 7 = 0 by decide, Tape.nth_zero])).symm

/-- The machine halts after a number of steps. -/
inductive HaltsIn (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))) :
    Nat → TM0.Cfg (Fin (m + 1)) (Fin (k + 1)) → TM0.Cfg (Fin (m + 1)) (Fin (k + 1)) → Prop where
  | stop {c} : TM0.step M c = none → HaltsIn M 0 c c
  | step {n c d e} : TM0.step M c = some d → HaltsIn M n d e → HaltsIn M (n + 1) c e

/-- Halting with and without the count. -/
theorem haltsIn_iff (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1)))
    {c d : TM0.Cfg (Fin (m + 1)) (Fin (k + 1))} :
    (∃ n, HaltsIn M n c d) ↔ d ∈ Turing.eval (TM0.step M) c := by
  rw [Turing.mem_eval]
  constructor
  · rintro ⟨n, h⟩
    induction h with
    | stop h => exact ⟨.refl, h⟩
    | step h _ ih => exact ⟨.head h ih.1, ih.2⟩
  · rintro ⟨h, hd⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .stop hd⟩
    | head h _ ih => exact ih.elim fun n hn => ⟨n + 1, .step h hn⟩

variable {cells : Cells} {bound : Nat} {ι : Type} {F G : ι → Int → Nat} {p : Program}

/-- Running one of many cases. -/
theorem uniform_dispatch (hc : cells.ExactTo bound) (hb : 1 ≤ bound) {z : Int} (hz : z ≠ 2)
    (hF : ∀ i, F i z = 0) (hF2 : ∀ i, F i 2 = 0) (hG : ∀ i, G i z = 0) (hG2 : ∀ i, G i 2 = 0) :
    ∀ (ps : List Program) (n : Nat), n ≤ bound → ps[n]? = some p → Uniform cells p F G →
      Uniform cells (dispatch z ps) (fun i => update (F i) z n) G := by
  intro ps
  induction ps with
  | nil => intro n _ h; cases h
  | cons first rest ih =>
      intro n hn h hp
      have h2 : ∀ i, update (F i) z n 2 = 0 := fun i => by
        rw [Function.update_of_ne hz.symm]; exact hF2 i
      have hset := uniform_incs hc 2 1 (fun i => update (F i) z n) fun i => by
        dsimp only; rw [h2 i]; omega
      refine uniform_append (uniform_congr hset (fun _ => rfl)
        (G' := fun i => update (update (F i) z n) 2 1) fun i => by dsimp only; rw [h2 i]) ?_
      have hz1 : ∀ i, update (update (F i) z n) 2 1 z = n := fun i => by
        rw [Function.update_of_ne hz, Function.update_self]
      cases n with
      | zero =>
          cases h
          refine uniform_append (uniform_while_zero hz1)
            (uniform_while_once (fun i => ?_)
            (uniform_append (uniform_dec hc 2 _ (fun _ => 0) (fun i => ?_) fun _ => hb)
              (uniform_congr hp (fun i => ?_) fun _ => rfl)) hG2)
          · rw [Function.update_self]; exact Nat.one_ne_zero
          · dsimp only; rw [Function.update_self]
          · rw [Function.update_idem, ← hF i, Function.update_eq_self, hF i, ← hF2 i,
              Function.update_eq_self]
      | succ n =>
          have hrest := ih n (by omega) h hp
          refine uniform_append (uniform_while_once (fun i => ?_)
            (uniform_append (uniform_dec hc z _ (fun _ => n) hz1 fun _ => hn)
              (uniform_append (uniform_dec hc 2 _ (fun _ => 0) (fun i => ?_) fun _ => hb)
                (uniform_congr hrest (fun i => ?_) fun _ => rfl))) hG)
            (uniform_while_zero hG2)
          · rw [hz1 i]; exact Nat.succ_ne_zero n
          · dsimp only
            rw [Function.update_of_ne hz.symm, Function.update_self]
          · have h0 : update (F i) z n 2 = 0 := by
              rw [Function.update_of_ne hz.symm]; exact hF2 i
            rw [Function.update_comm hz.symm, Function.update_idem, Function.update_idem,
              ← h0, Function.update_eq_self]

/-- Staying. -/
theorem uniform_jump_zero {z : Int} (d : Int) (h0 : ∀ i, F i z = 0) :
    Uniform cells (jump z d) F F :=
  uniform_atCell_assoc ⟨1, fun i => ⟨1, Nat.le_refl _,
    .skip ((congrArg (F i) (Int.zero_add z)).trans (h0 i)) (.nil _)⟩⟩

/-- Moving to another block. -/
theorem uniform_jump_one (hc : cells.ExactTo bound) (hb : 1 ≤ bound) {z d : Int} (hd : d ≠ 0)
    (h1 : ∀ i, F i z = 1) (h0 : ∀ i, F i (d + z) = 0) :
    Uniform cells (jump z d) F fun i => view d (update (F i) z 0) := by
  refine uniform_atCell_assoc ⟨d.natAbs + 1 + 1 + 1, fun i => ?_⟩
  have hcell : view z (F i) 0 = 1 := (congrArg (F i) (Int.zero_add z)).trans (h1 i)
  have hmove := takes_movePtr cells 0 d (view z (update (F i) z 0))
  rw [Int.sub_zero] at hmove
  have hswap : view d (view z (update (F i) z 0)) = view z (view d (update (F i) z 0)) := by
    rw [view_view, view_view, Int.add_comm]
  rw [hswap] at hmove
  refine ⟨d.natAbs + 1 + 1 + 1, Nat.le_refl _, ?_⟩
  refine .again (n' := 1) (fun h => Nat.one_ne_zero (hcell.symm.trans h)) (.dec ?_) (.skip ?_
    (.nil _))
  · dsimp only
    rw [hcell, hc.decr_eq 0 (by omega), update_view]
    exact hmove
  · change update (F i) z 0 (0 + z + d) = 0
    rw [Function.update_of_ne (by omega), show 0 + z + d = d + z by omega]
    exact h0 i

/-- Storing the symbol, moving and storing the state. `H` is the tape after
    moving, but for the new state. -/
theorem uniform_settle (hc : cells.ExactTo bound) {H H' : ι → Int → Nat} {b q : Nat}
    (hb : b ≤ bound) (hq : q ≤ bound) (h3 : ∀ i, F i 3 = 0) (h1 : ∀ i, F i 1 = 0)
    (hjump : Uniform cells (jump 5 7) (fun i => update (F i) 1 b) H)
    (hjump' : Uniform cells (jump 6 (-7)) H fun i => update (H' i) 4 q)
    (h4 : ∀ i, H' i 4 = 0) (h0 : ∀ i, H' i 0 = 0) :
    Uniform cells settle (fun i => update (F i) 3 b) fun i => update (H' i) 0 q :=
  uniform_append (uniform_transfer hc (by decide) b hb h3 h1)
    (uniform_append hjump (uniform_append hjump'
      (uniform_transfer hc (by decide) q hq h4 h0)))

/-- The tape of the program after a step. -/
def after (T : Tape (Fin (m + 1))) : Option (Fin (k + 1) × TM0.Stmt (Fin (m + 1))) → Int → Nat
  | none => layout (none : Option (Fin (k + 1))) T
  | some (q, .write b) => layout (some q) (T.write b)
  | some (q, .move d) => layout (some q) (T.move d)

/-- The tape while an instruction is carried out: the state and the symbol are
    used up. -/
def bare (T : Tape (Fin (m + 1))) : Int → Nat := update (squares T) 1 0

/-- Adding to an empty cell. -/
theorem uniform_put (hc : cells.ExactTo bound) (z : Int) {c : Nat} (hb : c ≤ bound)
    (hF : ∀ i, F i z = 0) : Uniform cells (incsAt z c) F fun i => update (F i) z c :=
  uniform_congr (uniform_incs hc z c F fun i => by rw [hF i]; omega) (fun _ => rfl)
    fun i => by rw [hF i, Nat.zero_add]

/-- Carrying out an instruction. -/
theorem uniform_act (hc : cells.ExactTo bound) (hm : m ≤ bound) (hk : k + 1 ≤ bound)
    (a : Fin (m + 1)) (o : Option (Fin (k + 1) × TM0.Stmt (Fin (m + 1)))) :
    ∃ G : {T : Tape (Fin (m + 1)) // T.head = a} → Int → Nat,
      (∀ T, G T 0 = 0 ∧ G T 1 = 0 ∧ G T 2 = 0) ∧
      Uniform cells (act a o) (fun T => bare T.1) G ∧
      Uniform cells settle G fun T => after T.1 o := by
  have ha := a.isLt
  have hb : 1 ≤ bound := by omega
  have hsq : ∀ (T : {T : Tape (Fin (m + 1)) // T.head = a}),
      squares T.1 = update (squares T.1) 1 a := fun T => by
    have h := squares_head T.1
    rwa [T.2] at h
  rcases o with _ | ⟨q, d | b⟩
  · refine ⟨fun T => update (bare T.1) 3 a, fun T => ⟨rfl, rfl, rfl⟩,
      uniform_congr (uniform_incs hc 3 a _ fun T => ?_) (fun _ => rfl) fun T => ?_,
      uniform_congr (uniform_settle hc (F := fun T => bare T.1) (b := a) (q := 0)
        (H' := fun T => squares T.1) (by omega) (Nat.zero_le _) (fun _ => rfl) (fun _ => rfl)
        (uniform_jump_zero 7 fun _ => rfl) (uniform_congr (uniform_jump_zero (F := fun T =>
          squares T.1) (-7) fun _ => rfl) (fun T => ?_) fun T => ?_) (fun _ => rfl)
          fun _ => rfl) (fun _ => rfl) fun _ => rfl⟩
    · change 0 + _ ≤ _; omega
    · change _ = update _ 3 (0 + _); rw [Nat.zero_add]
    · change update (update (squares T.1) 1 0) 1 _ = _
      rw [Function.update_idem]; exact (hsq T).symm
    · exact Function.update_eq_self_iff.mpr rfl
  · cases d with
    | right =>
        refine ⟨fun T => update (update (update (bare T.1) 3 a) 5 1) 11 (q + 1),
          fun T => ⟨rfl, rfl, rfl⟩,
          uniform_append (uniform_put hc 3 (by omega) fun _ => rfl)
            (uniform_append (uniform_put hc 5 hb fun _ => rfl)
              (uniform_put hc 11 (by omega) fun _ => rfl)),
          uniform_congr (uniform_settle hc (b := a) (q := q + 1)
          (F := fun T => update (update (bare T.1) 5 1) 11 (q + 1))
          (H' := fun T => squares (T.1.move .right)) (by omega) (by omega)
          (fun _ => rfl) (fun _ => rfl)
          (uniform_jump_one hc hb (by decide) (fun _ => rfl) fun _ => rfl)
          (uniform_congr (uniform_jump_zero (F := fun T =>
            update (squares (T.1.move .right)) 4 (q + 1)) (-7) fun _ => rfl)
            (fun T => ?_) fun _ => rfl)
          (fun _ => rfl) fun _ => rfl) (fun T => ?_) fun _ => rfl⟩
        · dsimp only
          rw [squares_right, bare, hsq T]
          funext j
          simp only [view, squares, Function.update_apply]
          split_ifs <;> first | rfl | omega
        · dsimp only
          funext j
          simp only [Function.update_apply]
          split_ifs <;> first | rfl | omega
    | left =>
        refine ⟨fun T => update (update (update (bare T.1) 3 a) 6 1) (-3) (q + 1),
          fun T => ⟨rfl, rfl, rfl⟩,
          uniform_append (uniform_put hc 3 (by omega) fun _ => rfl)
            (uniform_append (uniform_put hc 6 hb fun _ => rfl)
              (uniform_put hc (-3) (by omega) fun _ => rfl)),
          uniform_congr (uniform_settle hc (b := a) (q := q + 1)
          (F := fun T => update (update (bare T.1) 6 1) (-3) (q + 1))
          (H' := fun T => squares (T.1.move .left)) (by omega) (by omega)
          (fun _ => rfl) (fun _ => rfl)
          (uniform_jump_zero 7 fun _ => rfl)
          (uniform_congr (uniform_jump_one (F := fun T =>
            update (update (update (bare T.1) 6 1) (-3) (q + 1)) 1 a) hc hb (by decide)
            (fun _ => rfl) fun _ => rfl) (fun _ => rfl) fun T => ?_)
          (fun _ => rfl) fun _ => rfl) (fun T => ?_) fun _ => rfl⟩
        · dsimp only
          rw [squares_left, bare, hsq T]
          funext j
          simp only [view, squares, Function.update_apply]
          split_ifs <;> first | rfl | omega
        · dsimp only
          funext j
          simp only [Function.update_apply]
          split_ifs <;> first | rfl | omega
  · refine ⟨fun T => update (update (bare T.1) 3 b) 4 (q + 1), fun T => ⟨rfl, rfl, rfl⟩,
      uniform_append (uniform_put hc 3 (by omega) fun _ => rfl)
        (uniform_put hc 4 (by omega) fun _ => rfl),
      uniform_congr (uniform_settle hc (b := b) (q := q + 1)
        (F := fun T => update (bare T.1) 4 (q + 1)) (H' := fun T => squares (T.1.write b))
        (by omega) (by omega) (fun _ => rfl) (fun _ => rfl)
        (uniform_jump_zero 7 fun _ => rfl)
        (uniform_congr (uniform_jump_zero (F := fun T =>
          update (squares (T.1.write b)) 4 (q + 1)) (-7) fun _ => ?_) (fun T => ?_) fun _ => rfl)
        (fun _ => ?_) fun _ => ?_) (fun T => ?_) fun _ => rfl⟩
    · rfl
    · dsimp only
      rw [squares_write, bare]
      funext j
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | omega
    · rfl
    · rfl
    · dsimp only
      funext j
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | omega

/-- One step for a given state and symbol. -/
theorem uniform_body (hc : cells.ExactTo bound) (hm : m ≤ bound) (hk : k + 1 ≤ bound)
    (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))) (q : Fin (k + 1)) (a : Fin (m + 1)) :
    Uniform cells (body M) (fun T : {T : Tape (Fin (m + 1)) // T.head = a} => layout (some q) T.1)
      fun T => after T.1 (M q a) := by
  have ha := a.isLt
  have hq := q.isLt
  have hb : 1 ≤ bound := by omega
  rcases uniform_act hc hm hk a (M q a) with ⟨G, hG, hact, hsettle⟩
  have hin := uniform_dispatch hc hb (z := 1) (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun T => (hG T).2.1) (fun T => (hG T).2.2)
    (List.ofFn fun a => act a (M q a)) a (by omega)
    (by rw [List.getElem?_ofFn, dif_pos a.isLt]) hact
  have hout := uniform_dispatch hc hb (z := 0) (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun T => (hG T).1) (fun T => (hG T).2.2)
    (List.ofFn fun q => dispatch 1 (List.ofFn fun a => act a (M q a))) q (by omega)
    (by rw [List.getElem?_ofFn, dif_pos q.isLt]) hin
  refine uniform_append (uniform_dec hc 0 _ (fun _ => q) (fun _ => rfl) fun _ => by
      dsimp only; omega)
    (uniform_append (uniform_congr hout (fun T => ?_) fun _ => rfl) hsettle)
  have h := squares_head T.1
  rw [T.2] at h
  rw [layout, bare, Function.update_idem, Function.update_idem, ← h]

/-- One step of the machine takes a bounded number of steps. -/
theorem body_takes (hc : cells.ExactTo bound) (hm : m ≤ bound) (hk : k + 1 ≤ bound)
    (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))) :
    ∃ K, ∀ q T, ∃ n ≤ K, Takes cells (body M) (layout (some q) T) (after T (M q T.head)) n := by
  choose f hf using uniform_body hc hm hk M
  refine ⟨Finset.univ.sup fun c : Fin (k + 1) × Fin (m + 1) => f c.1 c.2, fun q T => ?_⟩
  rcases hf q T.head ⟨T, rfl⟩ with ⟨n, hn, h⟩
  exact ⟨n, Nat.le_trans hn (Finset.le_sup (f := fun c : Fin (k + 1) × Fin (m + 1) => f c.1 c.2)
    (Finset.mem_univ (q, T.head))), h⟩

/-- What the tape holds after a step. -/
theorem after_eq (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1)))
    (c : TM0.Cfg (Fin (m + 1)) (Fin (k + 1))) :
    (TM0.step M c = none ∧ after c.Tape (M c.q c.Tape.head) = layout (none : Option (Fin (k + 1)))
      c.Tape) ∨
    ∃ d, TM0.step M c = some d ∧
      after c.Tape (M c.q c.Tape.head) = layout (some d.q) d.Tape := by
  rcases c with ⟨q, T⟩
  unfold TM0.step
  dsimp only
  rcases M q T.head with _ | ⟨q', d | b⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, rfl, rfl⟩
  · exact .inr ⟨_, rfl, rfl⟩

/-- The loop follows the machine until it halts. -/
theorem compile_takes {M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))} {K : Nat}
    (hK : ∀ q T, ∃ n ≤ K, Takes cells (body M) (layout (some q) T) (after T (M q T.head)) n)
    {n : Nat} {c d : TM0.Cfg (Fin (m + 1)) (Fin (k + 1))} (h : HaltsIn M n c d) :
    ∃ N ≤ (K + 2) * (n + 1), Takes cells (compile M) (layout (some c.q) c.Tape)
      (layout (none : Option (Fin (k + 1))) d.Tape) N := by
  induction h with
  | @stop c h =>
      rcases hK c.q c.Tape with ⟨n, hn, hb⟩
      rcases after_eq M c with ⟨_, he⟩ | ⟨d, hd, _⟩
      · rw [he] at hb
        exact ⟨n + 1 + 1, by omega, .again (Nat.succ_ne_zero _) hb (.skip rfl (.nil _))⟩
      · cases h.symm.trans hd
  | @step n c d e h _ ih =>
      rcases ih with ⟨N, hN, hr⟩
      rcases hK c.q c.Tape with ⟨n', hn, hb⟩
      rcases after_eq M c with ⟨hd, _⟩ | ⟨d', hd, he⟩
      · cases h.symm.trans hd
      · cases h.symm.trans hd
        rw [he] at hb
        exact ⟨n' + N + 1, by rw [Nat.mul_succ]; omega, .again (Nat.succ_ne_zero _) hb hr⟩

/-- If the program stops, so does the machine. -/
theorem halts_of_compile {M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))} {K : Nat}
    (hK : ∀ q T, ∃ n ≤ K, Takes cells (body M) (layout (some q) T) (after T (M q T.head)) n)
    (rest : Program) {t : State} : ∀ (N : Nat) (c : TM0.Cfg (Fin (m + 1)) (Fin (k + 1)))
      (s : State), Sees s (layout (some c.q) c.Tape) → RunsIn cells N (compile M ++ rest, s) t →
      ∃ n ≤ N, ∃ d, HaltsIn M n c d := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
      intro c s hs h
      have hcur : s.currentVal ≠ 0 := fun h0 => by
        have h1 := hs 0
        rw [Int.add_zero] at h1
        exact Nat.succ_ne_zero _ (h1.symm.trans h0)
      cases h with
      | step hst h =>
          cases (if_neg hcur).symm.trans hst
          rw [List.append_assoc] at h
          rcases hK c.q c.Tape with ⟨n, _, hb⟩
          rcases runsIn_of_takes hb hs with ⟨s', hs', hrun⟩
          rcases (hrun _ t _).2 h with ⟨N', rfl, h'⟩
          rcases after_eq M c with ⟨hd, _⟩ | ⟨d, hd, he⟩
          · exact ⟨0, Nat.zero_le _, c, .stop hd⟩
          · rw [he] at hs'
            rcases ih N' (by omega) d s' hs'.1 h' with ⟨n', hn', e, he⟩
            exact ⟨n' + 1, by omega, e, .step hd he⟩

end Tm

open Tm Turing in
/-- The program follows the machine at constant cost. If the machine halts in `n`
    steps, the program halts in at most `K * (n + 1)` with the same tape, and if the
    program halts then so does the machine. -/
theorem turing_simulated {m k bound : Nat} {cells : Cells} (hc : cells.ExactTo bound)
    (hm : m ≤ bound) (hk : k + 1 ≤ bound) (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))) :
    ∃ K, ∀ (c : TM0.Cfg (Fin (m + 1)) (Fin (k + 1))) (s : State),
      Sees s (layout (some c.q) c.Tape) →
      (∀ n d, HaltsIn M n c d → ∃ N ≤ K * (n + 1), ∃ t, RunsIn cells N (compile M, s) t ∧
        Ends s t (layout (none : Option (Fin (k + 1))) d.Tape)) ∧
      ∀ N t, RunsIn cells N (compile M, s) t → ∃ n ≤ N, ∃ d, HaltsIn M n c d := by
  rcases body_takes hc hm hk M with ⟨K, hK⟩
  refine ⟨K + 2, fun c s hs => ⟨fun n d h => ?_, fun N t h => ?_⟩⟩
  · rcases compile_takes hK h with ⟨N, hN, h⟩
    rcases runsIn_of_takes h hs with ⟨t, ht, hrun⟩
    exact ⟨N, hN, t, by have := (hrun [] t 0).1 (.halt t); rwa [List.append_nil] at this, ht⟩
  · exact halts_of_compile hK [] N c s hs (by rwa [List.append_nil])

end LeanBF
