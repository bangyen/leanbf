/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Parser

/-!
# Writing Programs as Source

`render` turns a program back into Brainfuck source, and parsing that source
gives the program again. So every `Program` is what some source parses to, and
different programs have different sources.

It also makes long sources cheap to check. A source built from pieces parses to
the program built from the same pieces, so each piece can be checked alone.

## Main definitions

* `renderOne`: The source of one instruction.
* `render`: The source of a program, as a list of characters.
* `sourceOf`: The source of a program.

## Theorems

* `render_append`: The source of two programs in a row.
* `render_loop`: The source of a loop.
* `render_loop_cons`: The source starting with a loop.
* `parseAux_render`: The parser reads back what `render` writes.
* `parse_of_toList`: A source spelled like `render p` parses to `p`.
* `parse_sourceOf`: Parsing the source of a program gives the program.
* `render_injective`: Different programs have different sources.
-/

namespace LeanBF

mutual

/-- The source of one instruction, as a list of characters. -/
def renderOne : Instruction → List Char
  | .inc_ptr => ['>']
  | .dec_ptr => ['<']
  | .inc_val => ['+']
  | .dec_val => ['-']
  | .read => [',']
  | .write => ['.']
  | .loop body => '[' :: (render body ++ [']'])

/-- The source of a program, as a list of characters. -/
def render : Program → List Char
  | [] => []
  | c :: p => renderOne c ++ render p

end

/-- The source of a program. -/
def sourceOf (p : Program) : String := String.ofList (render p)

/-- The source of two programs in a row is their sources in a row. -/
theorem render_append : ∀ p q : Program, render (p ++ q) = render p ++ render q
  | [], _ => rfl
  | c :: p, q => (congrArg (renderOne c ++ ·) (render_append p q)).trans
      (List.append_assoc _ _ _).symm

/-- The source of a loop is the source of its body in brackets. -/
theorem render_loop (body : Program) : render [.loop body] = '[' :: (render body ++ [']']) :=
  List.append_nil _

/-- The source starting with a loop. -/
theorem render_loop_cons (body p : Program) :
    render (.loop body :: p) = '[' :: (render body ++ ']' :: render p) :=
  congrArg ('[' :: ·) (List.append_assoc _ _ _)

/-- With enough fuel the parser reads back what `render` writes, whether the
    input ends there or a bracket closes. -/
theorem parseAux_render : ∀ (p : Program) (fuel : Nat) (t : List Char),
    (t = [] ∨ ∃ r, t = ']' :: r) → (render p).length + t.length ≤ fuel →
      parseAux fuel (render p ++ t) = (p, t.tail)
  | [], 0, [], _, _ => rfl
  | [], 0, _ :: _, _, hf => absurd hf (by rw [List.length_cons]; omega)
  | [], _ + 1, _, .inl rfl, _ => rfl
  | [], _ + 1, _, .inr ⟨_, rfl⟩, _ => rfl
  | c :: p, 0, _, _, hf => absurd hf (by
      cases c with
      | loop body => rw [render_loop_cons, List.length_cons]; omega
      | _ => change ¬(render p).length + 1 + _ ≤ 0; omega)
  | .inc_ptr :: p, f + 1, t, ht, hf =>
      congrArg (fun r => (.inc_ptr :: r.1, r.2)) (parseAux_render p f t ht (by
        change (render p).length + 1 + _ ≤ _ at hf; omega))
  | .dec_ptr :: p, f + 1, t, ht, hf =>
      congrArg (fun r => (.dec_ptr :: r.1, r.2)) (parseAux_render p f t ht (by
        change (render p).length + 1 + _ ≤ _ at hf; omega))
  | .inc_val :: p, f + 1, t, ht, hf =>
      congrArg (fun r => (.inc_val :: r.1, r.2)) (parseAux_render p f t ht (by
        change (render p).length + 1 + _ ≤ _ at hf; omega))
  | .dec_val :: p, f + 1, t, ht, hf =>
      congrArg (fun r => (.dec_val :: r.1, r.2)) (parseAux_render p f t ht (by
        change (render p).length + 1 + _ ≤ _ at hf; omega))
  | .read :: p, f + 1, t, ht, hf =>
      congrArg (fun r => (.read :: r.1, r.2)) (parseAux_render p f t ht (by
        change (render p).length + 1 + _ ≤ _ at hf; omega))
  | .write :: p, f + 1, t, ht, hf =>
      congrArg (fun r => (.write :: r.1, r.2)) (parseAux_render p f t ht (by
        change (render p).length + 1 + _ ≤ _ at hf; omega))
  | .loop body :: p, f + 1, t, ht, hf => by
      rw [render_loop_cons, List.length_cons, List.length_append, List.length_cons] at hf
      have hbody := parseAux_render body f (']' :: (render p ++ t)) (.inr ⟨_, rfl⟩) (by
        rw [List.length_cons, List.length_append]; omega)
      have hrest := parseAux_render p f t ht (by omega)
      rw [render_loop_cons, List.cons_append, List.append_assoc, List.cons_append]
      change ((.loop (parseAux f (render body ++ ']' :: (render p ++ t))).1 ::
          (parseAux f (parseAux f (render body ++ ']' :: (render p ++ t))).2).1 : Program),
        (parseAux f (parseAux f (render body ++ ']' :: (render p ++ t))).2).2) = _
      rw [hbody]
      change ((.loop body :: (parseAux f (render p ++ t)).1 : Program),
        (parseAux f (render p ++ t)).2) = _
      rw [hrest]

/-- A source spelled like `render p` parses to `p`. -/
theorem parse_of_toList {source : String} {p : Program} (h : source.toList = render p) :
    parse source = p := by
  have hp := parseAux_render p (render p).length [] (.inl rfl) (Nat.le_refl _)
  rw [List.append_nil] at hp
  unfold parse
  rw [h, hp]

/-- Parsing the source of a program gives the program. -/
theorem parse_sourceOf (p : Program) : parse (sourceOf p) = p :=
  parse_of_toList String.toList_ofList

/-- Different programs have different sources. -/
theorem render_injective {p q : Program} (h : render p = render q) : p = q := by
  rw [← parse_sourceOf p, ← parse_sourceOf q]
  exact congrArg (fun cs => parse (String.ofList cs)) h

end LeanBF
