/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Turing
import Mathlib.Tactic.Ring

/-!
# Turing Machines with Input and Output

`Tm.run` reads its input, runs the machine and writes what it leaves on the tape.
All of it together takes at most `K` steps for every step of the machine, every
symbol read and every symbol written (`turing_computes`). The other compilers in
this library take exponential time.

## Main definitions

* `look`: The tape as seen from the symbol under the head.
* `start`: The state a program starts in.

## Theorems

* `look_move`: Moving by a block.
* `sees_head`: The value under the pointer.
* `goes_movePtr`: Moving the pointer.
* `goes_read`: Reading a symbol.
* `goes_next`: Reading the next symbol, a block further on.
* `mk_blank`: A blank at the end makes no difference.
* `goes_fill`: Reading the input.
* `takes_back`: Going back to the start of the input.
* `goes_load`: The loader.
* `goes_print`: The printer.
* `turing_computes`: Machines run at constant cost, input and output included.
-/

namespace LeanBF

open Function (update)

namespace Tm

open Turing Compiler Unary

variable {m k : Nat} {cells : Cells} {bound : Nat}

/-- The tape as seen from the symbol under the head. -/
def look (T : Tape (Fin (m + 1))) : Int → Nat := view 1 (squares T)

/-- The state a program starts in: an empty tape and the input. -/
def start (l : List (Fin (m + 1))) : State := { State.mkEmpty with input := l.map Fin.val }

/-- Moving by a block. -/
theorem look_move (T : Tape (Fin (m + 1))) :
    view 7 (look T) = look (T.move .right) ∧ view (-7) (look T) = look (T.move .left) := by
  unfold look
  rw [squares_right, squares_left, view_view, view_view, view_view, view_view]
  exact ⟨rfl, rfl⟩

/-- The value under the pointer. -/
theorem sees_head {s : State} {T : Tape (Fin (m + 1))} (h : Sees s (look T)) :
    s.currentVal = T.head := by
  have h0 := h 0
  rw [Int.add_zero] at h0
  refine h0.trans ?_
  change squares T 1 = _
  rw [squares_head T, Function.update_self]

/-- Moving the pointer. -/
theorem goes_movePtr {s : State} {V : Int → Nat} (h : Sees s V) (d : Int) :
    ∃ s', Ends s s' (view d V) ∧ Goes cells (movePtr 0 d) d.natAbs s s' := by
  have hm := takes_movePtr cells 0 d V
  rw [Int.sub_zero] at hm
  exact runsIn_of_takes hm h

/-- Reading a symbol. -/
theorem goes_read (hc : cells.ExactTo bound) (hm : m ≤ bound) {s : State}
    {T : Tape (Fin (m + 1))} (h : Sees s (look T)) {l : List (Fin (m + 1))}
    (hi : s.input = l.map Fin.val) :
    ∃ s', Sees s' (look (T.write l.headI)) ∧ s'.input = l.tail.map Fin.val ∧
      s'.output = s.output ∧ Goes cells [.read] 1 s s' := by
  refine ⟨{ s with
    tape := fun i => if i = s.ptr then cells.store (s.input.headD 0) else s.tape i
    input := s.input.tail }, fun j => ?_, ?_, rfl, goes_step fun _ => rfl⟩
  · have hval : cells.store (s.input.headD 0) = (l.headI : Fin (m + 1)).val := by
      rw [hi]
      cases l with
      | nil => exact hc.store_eq 0 (Nat.zero_le _)
      | cons a l => exact hc.store_eq a (Nat.le_trans (Nat.lt_succ_iff.mp a.isLt) hm)
    change (if s.ptr + j = s.ptr then cells.store (s.input.headD 0) else s.tape (s.ptr + j)) = _
    rw [hval, h j]
    unfold look
    rw [squares_write, ← update_view, Function.update_apply]
    exact if_congr (by omega) rfl rfl
  · change s.input.tail = _
    rw [hi, List.map_tail]

/-- Reading the next symbol, a block further on. -/
theorem goes_next (hc : cells.ExactTo bound) (hm : m ≤ bound) (l : List (Fin (m + 1)))
    (x : Fin (m + 1)) (L : List (Fin (m + 1))) (s : State)
    (hs : Sees s (look (Tape.mk' (.mk L) (.mk [x])))) (hi : s.input = l.map Fin.val) :
    ∃ s', Sees s' (look (Tape.mk' (.mk (x :: L)) (.mk [l.headI]))) ∧
      s'.input = l.tail.map Fin.val ∧ s'.output = s.output ∧
      Goes cells (movePtr 0 7 ++ [.read]) 8 s s' := by
  rcases goes_movePtr (cells := cells) hs 7 with ⟨u, ⟨hu, hi', ho⟩, h⟩
  rw [(look_move _).1, Tape.move_right_mk'] at hu
  rcases goes_read hc hm hu (hi'.trans hi) with ⟨s', hs', hi'', ho', h'⟩
  rw [Tape.write_mk'] at hs'
  exact ⟨s', hs', hi'', ho'.trans ho, goes_append h h'⟩

/-- A blank at the end makes no difference. -/
theorem mk_blank : (ListBlank.mk [(0 : Fin (m + 1))]) = .mk [] :=
  ListBlank.cons_head_tail (.mk [])

/-- Reading the input. -/
theorem goes_fill (hc : cells.ExactTo bound) (hm : m ≤ bound) : ∀ (l : List (Fin (m + 1)))
    (x : Fin (m + 1)) (L : List (Fin (m + 1))) (s : State), x ≠ 0 → (∀ a ∈ l, a ≠ 0) →
    Sees s (look (Tape.mk' (.mk L) (.mk [x]))) → s.input = l.map Fin.val →
    ∃ s' n, n ≤ 9 * (l.length + 1) + 1 ∧ Goes cells [.loop (movePtr 0 7 ++ [.read])] n s s' ∧
      Sees s' (look (Tape.mk' (.mk (l.reverse ++ x :: L)) (.mk []))) ∧ s'.output = s.output := by
  intro l
  induction l with
  | nil =>
      intro x L s hx _ hs hi
      rcases goes_next hc hm [] x L s hs hi with ⟨u, hu, _, ho, h⟩
      have hcur : u.currentVal = 0 := sees_head hu
      refine ⟨u, 8 + 1 + 1, Nat.le_refl _, goes_again ?_ h (goes_skip _ hcur), ?_, ho⟩
      · rw [sees_head hs]; exact fun h0 => hx (Fin.ext h0)
      · rw [← mk_blank]; exact hu
  | cons y l ih =>
      intro x L s hx hl hs hi
      rcases goes_next hc hm (y :: l) x L s hs hi with ⟨u, hu, hi', ho, h⟩
      rcases ih y (x :: L) u (hl y List.mem_cons_self) (fun a ha => hl a (.tail _ ha)) hu hi'
        with ⟨s', n, hn, h', hs', ho'⟩
      refine ⟨s', 8 + n + 1, by rw [List.length_cons]; omega, goes_again ?_ h h', ?_,
        ho'.trans ho⟩
      · rw [sees_head hs]; exact fun h0 => hx (Fin.ext h0)
      · rw [List.reverse_cons, List.append_assoc]; exact hs'

/-- Going back to the start of the input. -/
theorem takes_back : ∀ L R : List (Fin (m + 1)), (∀ a ∈ L, a ≠ 0) →
    ∃ n ≤ 8 * L.length + 1, Takes cells [.loop (movePtr 0 (-7))]
      (look ((Tape.mk' (.mk L) (.mk R)).move .left))
      (look ((Tape.mk' (.mk []) (.mk (L.reverse ++ R))).move .left)) n := by
  intro L
  induction L with
  | nil =>
      intro R _
      refine ⟨1, Nat.le_refl _, .skip ?_ (.nil _)⟩
      rw [Tape.move_left_mk']
      rfl
  | cons x L ih =>
      intro R hL
      rcases ih (x :: R) (fun a ha => hL a (.tail _ ha)) with ⟨n, hn, h⟩
      have hmove := takes_movePtr cells 0 (-7) (look (Tape.mk' (.mk L) (.mk (x :: R))))
      rw [Int.sub_zero, (look_move _).2] at hmove
      rw [Tape.move_left_mk', List.reverse_cons, List.append_assoc]
      refine ⟨7 + n + 1, by rw [List.length_cons]; omega, .again ?_ hmove h⟩
      exact fun h0 => hL x List.mem_cons_self (Fin.ext h0)

/-- The loader. -/
theorem goes_load (hc : cells.ExactTo bound) (hm : m ≤ bound) (hb : 1 ≤ bound)
    {l : List (Fin (m + 1))} (hl : ∀ a ∈ l, a ≠ 0) :
    ∃ s' n, n ≤ 17 * l.length + 18 ∧ Goes cells load n (start l) s' ∧
      Sees s' (layout (some (0 : Fin (k + 1))) (Tape.mk₁ l)) ∧ s'.output = [] := by
  have hs0 : Sees (start l) (squares (Tape.mk' (.mk []) (.mk ([] : List (Fin (m + 1)))))) :=
    fun j => by
      have hnth : ∀ i, (Tape.mk' (.mk []) (.mk ([] : List (Fin (m + 1))))).nth i = 0 := fun i => by
        rcases i with (_ | n) | n
        · rfl
        · exact ListBlank.nth_mk _ _
        · exact ListBlank.nth_mk _ _
      unfold squares
      rw [hnth, Fin.val_zero, ite_self]
      rfl
  rcases goes_movePtr (cells := cells) hs0 1 with ⟨u₁, ⟨h₁, hi₁, ho₁⟩, g₁⟩
  rcases goes_read hc hm (T := Tape.mk' (.mk []) (.mk [])) h₁ hi₁ with ⟨u₂, h₂, hi₂, ho₂, g₂⟩
  rw [Tape.write_mk'] at h₂
  have hfill : ∃ u n, n ≤ 9 * l.length + 1 ∧
      Goes cells [.loop (movePtr 0 7 ++ [.read])] n u₂ u ∧
      Sees u (look (Tape.mk' (.mk l.reverse) (.mk []))) ∧ u.output = u₂.output := by
    cases l with
    | nil => exact ⟨u₂, 1, Nat.le_refl _, goes_skip _ (sees_head h₂), by rw [← mk_blank]; exact h₂,
        rfl⟩
    | cons x l =>
        rcases goes_fill hc hm l x [] u₂ (hl x List.mem_cons_self)
          (fun a ha => hl a (.tail _ ha)) h₂ hi₂ with ⟨u, n, hn, g, h, ho⟩
        exact ⟨u, n, by rw [List.length_cons]; exact hn, g, by rw [List.reverse_cons]; exact h, ho⟩
  rcases hfill with ⟨u₃, n₃, hn₃, g₃, h₃, ho₃⟩
  rcases goes_movePtr (cells := cells) h₃ (-7) with ⟨u₄, ⟨h₄, _, ho₄⟩, g₄⟩
  rw [(look_move _).2] at h₄
  rcases takes_back (cells := cells) l.reverse [] (fun a ha => hl a (List.mem_reverse.mp ha))
    with ⟨n₅, hn₅, t₅⟩
  rcases runsIn_of_takes t₅ h₄ with ⟨u₅, ⟨h₅, _, ho₅⟩, g₅⟩
  rw [List.reverse_reverse, List.append_nil, ← (look_move _).2] at h₅
  rcases goes_movePtr (cells := cells) h₅ 6 with ⟨u₆, ⟨h₆, _, ho₆⟩, g₆⟩
  have hlook : view 6 (view (-7) (look (Tape.mk' (.mk []) (.mk l)))) = squares (Tape.mk₁ l) := by
    unfold look
    rw [view_view, view_view]
    exact view_zero _
  rw [hlook] at h₆
  rcases (sees_step (cells := cells) h₆ []).2.2.1 with ⟨u₇, hst, h₇, _, ho₇⟩
  cases hst
  have g₇ : Goes cells [.inc_val] 1 u₆ (u₆.modifyCell cells.incr) := goes_step fun _ => rfl
  rw [List.length_reverse] at hn₅
  refine ⟨_, _, ?_, goes_append g₁ (goes_append g₂ (goes_append g₃ (goes_append g₄
    (goes_append g₅ (goes_append g₆ g₇))))), ?_, ?_⟩
  · change 1 + (1 + (n₃ + (7 + (n₅ + (6 + 1))))) ≤ _
    omega
  · have h0 : squares (Tape.mk₁ l) 0 = 0 := rfl
    rw [h0, hc.incr_eq 0 (by omega)] at h₇
    exact h₇
  · exact (ho₆.trans ho₅).trans (ho₄.trans (ho₃.trans (ho₂.trans ho₁)))

/-- The printer. -/
theorem goes_print {rest : List (Fin (m + 1))} : ∀ (out : List (Fin (m + 1))) (L : ListBlank _)
    (s : State), (∀ a ∈ out, a ≠ 0) → Sees s (look (Tape.mk' L (.mk (out ++ 0 :: rest)))) →
    ∃ s', Goes cells [.loop ([.write] ++ movePtr 0 7)] (9 * out.length + 1) s s' ∧
      s'.output = (out.map Fin.val).reverse ++ s.output := by
  intro out
  induction out with
  | nil => exact fun L s _ hs => ⟨s, goes_skip _ (sees_head hs), rfl⟩
  | cons x out ih =>
      intro L s hout hs
      have hcur : s.currentVal = x := sees_head hs
      have g₁ : Goes cells [.write] 1 s { s with output := s.currentVal :: s.output } :=
        goes_step fun _ => rfl
      rcases goes_movePtr (cells := cells) (s := { s with output := s.currentVal :: s.output })
        hs 7 with ⟨u, ⟨hu, _, ho⟩, g₂⟩
      rw [(look_move _).1, Tape.move_right_mk'] at hu
      rcases ih _ u (fun a ha => hout a (.tail _ ha)) hu with ⟨s', g₃, ho'⟩
      refine ⟨s', ?_, ?_⟩
      · have g := goes_again (fun h0 => hout x List.mem_cons_self (Fin.ext (hcur.symm.trans h0)))
          (goes_append g₁ g₂) g₃
        rw [show 1 + Int.natAbs 7 + (9 * out.length + 1) + 1 = 9 * (x :: out).length + 1 by
          rw [List.length_cons]; change 1 + 7 + _ + 1 = _; omega] at g
        exact g
      · rw [ho', ho, hcur, List.map_cons, List.reverse_cons, List.append_assoc]
        rfl

end Tm

open Tm Turing in
/-- Turing machines run at constant cost, input and output included. If the machine
    halts in `n` steps on the input `l`, with `out` from the head up to the next
    blank, then the program writes `out` after at most
    `K * (n + l.length + out.length + 1)` steps. If the program halts, so does the
    machine. -/
theorem turing_computes {m k bound : Nat} {cells : Cells} (hc : cells.ExactTo bound)
    (hm : m ≤ bound) (hk : k + 1 ≤ bound) (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))) :
    ∃ K, ∀ l : List (Fin (m + 1)), (∀ a ∈ l, a ≠ 0) →
      (∀ n d out rest, HaltsIn M n (TM0.init l) d → (∀ a ∈ out, a ≠ 0) →
        d.Tape.right₀ = .mk (out ++ 0 :: rest) →
        ∃ N ≤ K * (n + l.length + out.length + 1), ∃ t,
          RunsIn cells N (run M, start l) t ∧ t.output.reverse = out.map Fin.val) ∧
      ∀ N t, RunsIn cells N (run M, start l) t → ∃ n ≤ N, ∃ d, HaltsIn M n (TM0.init l) d := by
  rcases body_takes hc hm hk M with ⟨K, hK⟩
  refine ⟨K + 30, fun l hl => ?_⟩
  rcases goes_load (k := k) hc hm (by omega) hl with ⟨s₁, n₁, hn₁, g₁, h₁, ho₁⟩
  refine ⟨fun n d out rest h hout hd => ?_, fun N t h => ?_⟩
  · rcases compile_takes hK h with ⟨n₂, hn₂, t₂⟩
    rcases runsIn_of_takes t₂ h₁ with ⟨s₂, ⟨h₂, _, ho₂⟩, g₂⟩
    have hlay : layout (none : Option (Fin (k + 1))) d.Tape = squares d.Tape :=
      Function.update_eq_self_iff.mpr rfl
    rw [hlay] at h₂
    rcases goes_movePtr (cells := cells) h₂ 1 with ⟨s₃, ⟨h₃, _, ho₃⟩, g₃⟩
    have hT : d.Tape = Tape.mk' d.Tape.left (.mk (out ++ 0 :: rest)) := by
      rw [← hd, Tape.mk'_left_right₀]
    rw [hT] at h₃
    rcases goes_print (cells := cells) out _ s₃ hout h₃ with ⟨t, g₄, ho₄⟩
    refine ⟨_, ?_, t, ((goes_append g₁ (goes_append g₂ (goes_append g₃ g₄))) [] t 0).1 (.halt t),
      ?_⟩
    · change n₁ + (n₂ + (1 + (9 * out.length + 1))) + 0 ≤ _
      have hexp : (K + 30) * (n + l.length + out.length + 1) = (K + 2) * (n + 1) + 28 * (n + 1)
          + (K + 30) * (l.length + out.length) := by ring
      have hmul : 30 * (l.length + out.length) ≤ (K + 30) * (l.length + out.length) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · rw [ho₄, ho₃, ho₂, ho₁, List.append_nil, List.reverse_reverse]
  · rcases (g₁ _ t N).2 h with ⟨N', rfl, h'⟩
    rcases halts_of_compile hK print N' (TM0.init l) s₁ h₁ h' with ⟨n, hn, d, hd⟩
    exact ⟨n, by omega, d, hd⟩

end LeanBF
