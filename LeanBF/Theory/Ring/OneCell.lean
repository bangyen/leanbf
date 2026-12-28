/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Ring.Computes

/-!
# One Cell Is Not Enough

Three cells that hold any number compute everything (`ring_computes`). One does
not: whatever a halting program writes is at most its input plus a constant that
depends on the program alone (`one_cell_bound`), so no program for one cell
doubles its input.

The reason is in the loops. The body of a loop either has a loop or a `,` in it,
or it does not. If it does, the cell starts over from zero or from an input part
of the way through, and ends up near that. If it does not, the body adds or
subtracts, and a loop that halts must subtract. So no loop builds up a large
number.

## Main definitions

* `effect`: What a command does to one cell, the input and the output.
* `OneRun`: A run on one cell, following the shape of the program.
* `Flat`: No loop and no `,` at the top level.
* `shift`: What a flat program does to the cell.

## Theorems

* `oneRun_append_inv`: A run of a sequence is a run of each part.
* `oneRun_of_ring`: Runs on a ring of one cell are such runs.
* `flat_cons`: A flat program is flat after its first command.
* `shift_mono`: A larger cell stays larger.
* `shift_le`: A flat program adds at most its size.
* `oneRun_flat`: A flat program runs as `shift` says.
* `shift_lt_of_loop`: The body of a halting loop subtracts.
* `oneRun_input`: No input is made up.
* `oneRun_not_flat`: Otherwise the cell ends near the inputs.
* `oneRun_output`: Everything written is near the cell or the inputs.
* `one_cell_bound`: What one cell can write.
* `not_ringComputesFun_double`: One cell cannot double.
* `one_cell_not_enough`: One cell does not compute everything computable.
-/

namespace LeanBF

/-- What a command does to one cell, the input and the output. Moving the
    pointer does nothing. -/
def effect : Instruction → Nat × List Nat × List Nat → Option (Nat × List Nat × List Nat)
  | .inc_ptr, s => some s
  | .dec_ptr, s => some s
  | .inc_val, (v, i, o) => some (v + 1, i, o)
  | .dec_val, (v, i, o) => some (v - 1, i, o)
  | .read, (_, i, o) => some (i.headD 0, i.tail, o)
  | .write, (v, i, o) => some (v, i, v :: o)
  | .loop _, _ => none

/-- A run on one cell, following the shape of the program. -/
inductive OneRun : Program → Nat × List Nat × List Nat → Nat × List Nat × List Nat → Prop where
  | nil (s) : OneRun [] s s
  | cmd {c rest s s' t} : effect c s = some s' → OneRun rest s' t → OneRun (c :: rest) s t
  | skip {body rest s t} : s.1 = 0 → OneRun rest s t → OneRun (.loop body :: rest) s t
  | again {body rest s u t} : s.1 ≠ 0 → OneRun body s u → OneRun (.loop body :: rest) u t →
      OneRun (.loop body :: rest) s t

/-- A run of a sequence is a run of each part. -/
theorem oneRun_append_inv {r : Program} {s t : Nat × List Nat × List Nat} (h : OneRun r s t) :
    ∀ p q : Program, r = p ++ q → ∃ u, OneRun p s u ∧ OneRun q u t := by
  induction h with
  | nil s =>
      intro p q hr
      rcases List.append_eq_nil_iff.mp hr.symm with ⟨rfl, rfl⟩
      exact ⟨s, .nil s, .nil s⟩
  | cmd h hrest ih =>
      intro p q hr
      cases p with
      | nil => cases hr; exact ⟨_, .nil _, .cmd h hrest⟩
      | cons c p =>
          cases hr
          rcases ih p q rfl with ⟨u, hu, ht⟩
          exact ⟨u, .cmd h hu, ht⟩
  | skip h hrest ih =>
      intro p q hr
      cases p with
      | nil => cases hr; exact ⟨_, .nil _, .skip h hrest⟩
      | cons c p =>
          cases hr
          rcases ih p q rfl with ⟨u, hu, ht⟩
          exact ⟨u, .skip h hu, ht⟩
  | again h hbody hrest _ ih =>
      intro p q hr
      cases p with
      | nil => cases hr; exact ⟨_, .nil _, .again h hbody hrest⟩
      | cons c p =>
          cases hr
          rcases ih (_ :: p) q rfl with ⟨u, hu, ht⟩
          exact ⟨u, .again h hbody hu, ht⟩

/-- Runs on a ring of one cell are such runs. -/
theorem oneRun_of_ring {c : Program × RingState} {t : RingState}
    (h : RingRunsTo .unbounded c t) : ∀ {v : Nat} {i o : List Nat}, c.2 = ⟨0, [v], i, o⟩ →
      ∃ v', OneRun c.1 (v, i, o) (v', t.input, t.output) := by
  induction h with
  | halt s => rintro v i o rfl; exact ⟨v, .nil _⟩
  | step p s s' p' t hstep _ ih =>
      rintro v i o rfl
      match p with
      | [] => cases hstep
      | .loop body :: rest =>
          change (if v = 0 then _ else _) = _ at hstep
          by_cases h0 : v = 0
          · rw [if_pos h0] at hstep
            cases hstep
            rcases ih rfl with ⟨v', hv⟩
            exact ⟨v', .skip h0 hv⟩
          · rw [if_neg h0] at hstep
            cases hstep
            rcases ih rfl with ⟨v', hv⟩
            rcases oneRun_append_inv hv body (.loop body :: rest) (List.append_assoc _ _ _)
              with ⟨u, hu, ht⟩
            exact ⟨v', .again h0 hu ht⟩
      | .inc_ptr :: _ | .dec_ptr :: _ | .inc_val :: _ | .dec_val :: _ | .read :: _
      | .write :: _ =>
          cases hstep
          rcases ih rfl with ⟨v', hv⟩
          exact ⟨v', .cmd rfl hv⟩

/-- No loop and no `,` at the top level. -/
def Flat (p : Program) : Prop := ∀ c ∈ p, c ≠ .read ∧ ∀ body, c ≠ .loop body

/-- What a flat program does to the cell. -/
def shift : Program → Nat → Nat
  | [], v => v
  | .inc_val :: rest, v => shift rest (v + 1)
  | .dec_val :: rest, v => shift rest (v - 1)
  | _ :: rest, v => shift rest v

/-- A flat program is flat after its first command. -/
theorem flat_cons {c : Instruction} {rest : Program} (h : Flat (c :: rest)) : Flat rest :=
  fun d hd => h d (List.mem_cons_of_mem _ hd)

/-- A larger cell stays larger. -/
theorem shift_mono : ∀ (p : Program) {v w : Nat}, v ≤ w → shift p v ≤ shift p w
  | [], _, _, h => h
  | .inc_val :: rest, _, _, h => shift_mono rest (Nat.succ_le_succ h)
  | .dec_val :: rest, _, _, h => shift_mono rest (Nat.sub_le_sub_right h 1)
  | .inc_ptr :: rest, _, _, h | .dec_ptr :: rest, _, _, h | .read :: rest, _, _, h
  | .write :: rest, _, _, h | .loop _ :: rest, _, _, h => shift_mono rest h

/-- A flat program adds at most its size. -/
theorem shift_le : ∀ (p : Program) (v : Nat), shift p v ≤ v + sizeOf p
  | [], v => Nat.le_add_right _ _
  | c :: rest, v => by
      have h (w : Nat) := shift_le rest w
      have hsize : sizeOf (c :: rest) = 1 + sizeOf c + sizeOf rest := rfl
      have h0 := h v
      have h1 := h (v + 1)
      have h2 := h (v - 1)
      cases c <;> unfold shift <;> omega

/-- A flat program runs as `shift` says. -/
theorem oneRun_flat {p : Program} {s t : Nat × List Nat × List Nat} (h : OneRun p s t)
    (hp : Flat p) : t.1 = shift p s.1 := by
  induction h with
  | nil => rfl
  | @cmd c _ _ _ _ heff _ ih =>
      have hrest := ih (flat_cons hp)
      cases c with
      | read => exact absurd rfl (hp _ List.mem_cons_self).1
      | loop body => cases heff
      | inc_ptr | dec_ptr | inc_val | dec_val | write => cases heff; exact hrest
  | skip | again => exact absurd rfl ((hp _ List.mem_cons_self).2 _)

/-- The body of a halting loop subtracts, if it is flat. -/
theorem shift_lt_of_loop {body rest : Program} (hb : Flat body)
    {s t : Nat × List Nat × List Nat} (h : OneRun (.loop body :: rest) s t) (h0 : s.1 ≠ 0) :
    shift body s.1 < s.1 := by
  refine Nat.lt_of_not_le fun hle => ?_
  generalize hp : Instruction.loop body :: rest = p at h
  induction h with
  | nil => cases hp
  | cmd heff => cases hp; cases heff
  | skip hz => exact h0 hz
  | again _ hbody _ _ ih =>
      cases hp
      -- What the body leaves is no smaller, so the loop goes on for ever.
      have hu := oneRun_flat hbody hb
      have hmono := shift_mono body hle
      rw [← hu] at hle hmono
      exact ih (by omega) hmono rfl

variable {M : Nat}

/-- No input is made up. -/
theorem oneRun_input {p : Program} {s t : Nat × List Nat × List Nat} (h : OneRun p s t)
    (hM : ∀ x ∈ s.2.1, x ≤ M) : ∀ x ∈ t.2.1, x ≤ M := by
  induction h with
  | nil => exact hM
  | @cmd c _ _ _ _ heff _ ih =>
      cases c with
      | read => cases heff; exact ih fun x hx => hM x (List.mem_of_mem_tail hx)
      | loop body => cases heff
      | inc_ptr | dec_ptr | inc_val | dec_val | write => cases heff; exact ih hM
  | skip _ _ ih => exact ih hM
  | again _ _ _ ihb ih => exact ih (ihb hM)

/-- A program with a loop or a `,` leaves the cell near the inputs, whatever it
    held before. -/
theorem oneRun_not_flat {p : Program} {s t : Nat × List Nat × List Nat} (h : OneRun p s t)
    (hM : ∀ x ∈ s.2.1, x ≤ M) (hp : ¬Flat p) : t.1 ≤ M + sizeOf p := by
  induction h with
  | nil => exact absurd (fun _ hc => nomatch hc) hp
  | @cmd c rest s _ _ heff hrest ih =>
      have hsize : sizeOf (c :: rest) = 1 + sizeOf c + sizeOf rest := rfl
      by_cases hflat : Flat rest
      · cases c with
        | read =>
            cases heff
            have hhead : s.2.1.headD 0 ≤ M := by
              cases hi : s.2.1 with
              | nil => exact Nat.zero_le _
              | cons x _ => exact hM x (hi ▸ List.mem_cons_self)
            refine Nat.le_trans (Nat.le_of_eq (oneRun_flat hrest hflat))
              (Nat.le_trans (shift_le rest (s.2.1.headD 0)) ?_)
            omega
        | loop body => cases heff
        | inc_ptr | dec_ptr | inc_val | dec_val | write =>
            refine absurd (fun d hd => ?_) hp
            rcases List.mem_cons.mp hd with rfl | hd
            · exact ⟨nofun, nofun⟩
            · exact hflat d hd
      · have hrun := ih (oneRun_input (.cmd heff (.nil _)) hM) hflat
        omega
  | @skip body rest s _ h0 hrest ih =>
      have hsize : sizeOf (Instruction.loop body :: rest)
          = 1 + sizeOf (Instruction.loop body) + sizeOf rest := rfl
      by_cases hflat : Flat rest
      · have hrun := oneRun_flat hrest hflat
        have hle := shift_le rest s.1
        omega
      · have hrun := ih hM hflat
        omega
  | again _ hbody _ _ ih => exact ih (oneRun_input hbody hM) hp

/-- Everything written is near the cell or the inputs. -/
theorem oneRun_output {p : Program} {s t : Nat × List Nat × List Nat} (h : OneRun p s t)
    (hM : ∀ x ∈ s.2.1, x ≤ M) :
    ∀ x ∈ t.2.2, x ∈ s.2.2 ∨ x ≤ max s.1 (M + sizeOf p) + sizeOf p := by
  induction h with
  | nil => exact fun x hx => .inl hx
  | @cmd c rest s _ _ heff hrest ih =>
      have hsize : sizeOf (c :: rest) = 1 + sizeOf c + sizeOf rest := rfl
      rcases s with ⟨v, i, o⟩
      intro x hx
      have hx' := ih (oneRun_input (.cmd heff (.nil _)) hM) x hx
      cases c with
      | read =>
          cases heff
          have hhead : i.headD 0 ≤ M := by
            cases hi : i with
            | nil => exact Nat.zero_le _
            | cons x _ => exact hM x (hi ▸ List.mem_cons_self)
          exact hx'.imp id fun h => by try dsimp only at h ⊢; omega
      | loop body => cases heff
      | write =>
          cases heff
          rcases hx' with hmem | hle
          · rcases List.mem_cons.mp hmem with rfl | hmem
            · exact .inr (by omega)
            · exact .inl hmem
          · exact .inr (by try dsimp only at hle ⊢; omega)
      | inc_ptr | dec_ptr | inc_val | dec_val =>
          cases heff
          exact hx'.imp id fun h => by try dsimp only at h ⊢; omega
  | @skip body rest s _ h0 hrest ih =>
      have hsize : sizeOf (Instruction.loop body :: rest)
          = 1 + sizeOf (Instruction.loop body) + sizeOf rest := rfl
      exact fun x hx => (ih hM x hx).imp id fun h => by omega
  | @again body rest s u _ h0 hbody hrest ihb ih =>
      have hsize : sizeOf (Instruction.loop body :: rest)
          = 1 + (1 + sizeOf body) + sizeOf rest := by
        rw [List.cons.sizeOf_spec, Instruction.loop.sizeOf_spec]
      -- The next round starts no higher than this one, or near the inputs.
      have hu : u.1 ≤ max s.1 (M + sizeOf (Instruction.loop body :: rest)) := by
        by_cases hflat : Flat body
        · have hlt := shift_lt_of_loop hflat (.again h0 hbody hrest) h0
          have hrun := oneRun_flat hbody hflat
          omega
        · have hrun := oneRun_not_flat hbody hM hflat
          omega
      intro x hx
      rcases ih (oneRun_input hbody hM) x hx with hmem | hle
      · exact (ihb hM x hmem).imp id fun h => by omega
      · exact .inr (by omega)

/-- What one cell can write: the largest input plus a constant, at most. -/
theorem one_cell_bound (B : Program) {n : Nat} {l : List Nat} {t : RingState}
    (hl : ∀ x ∈ l, x ≤ n) (h : RingRunsTo .unbounded (B, .blank 1 l) t) :
    ∀ x ∈ t.output, x ≤ n + 2 * sizeOf B := by
  rcases oneRun_of_ring h (v := 0) (i := l) (o := []) rfl with ⟨v', hrun⟩
  intro x hx
  rcases oneRun_output hrun (M := n) hl x hx
    with hmem | hle
  · cases hmem
  · dsimp only at hle
    omega

/-- No program for one cell doubles its input. -/
theorem not_ringComputesFun_double (B : Program) :
    ¬RingComputesFun 1 B fun n => Part.some (2 * n) := by
  intro h
  rcases ((h (2 * sizeOf B + 1)).2 _).mpr (Part.mem_some _) with ⟨t, ht, hout⟩
  have hle : 2 * (2 * sizeOf B + 1) ≤ 2 * sizeOf B + 1 + 2 * sizeOf B := one_cell_bound B
    (fun x hx => Nat.le_of_eq (List.mem_singleton.mp hx)) ht _ (hout ▸ List.mem_cons_self)
  omega

/-- One cell does not compute every partial recursive function. -/
theorem one_cell_not_enough :
    ∃ f : Nat →. Nat, Nat.Partrec f ∧ ∀ B : Program, ¬RingComputesFun 1 B f :=
  ⟨fun n => Part.some (2 * n),
    Partrec.nat_iff.mp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp.partrec,
    not_ringComputesFun_double⟩

end LeanBF
