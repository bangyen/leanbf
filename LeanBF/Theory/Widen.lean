/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Widen
import LeanBF.Theory.Steps

/-!
# Small Cells Cost a Constant Factor

`Core.Widen` turns a program for cells that hold up to `B` into one for cells of
any size, down to a single bit. Here is the proof that it does the same, and that
each step becomes at most a fixed number of steps (`widen_simulates`). So the size
of the cells matters to what a program can do, and to how fast, only by a constant
factor.

`packed` is the state that belongs to a state. It is a function, not only a
relation, and a command takes `packed s` to `packed s'` exactly. The proof for a
command is a chain of scans along one block.

## Main definitions

* `Leads`: One configuration leads to another, in a number of steps from `1` to `K`.
* `block`: A block of the tape.
* `spread`: The tape with a block for every cell.
* `packed`: The state that belongs to a state.
* `Small`: The cells and the input hold at most `B`.

## Theorems

* `exactTo_capped`: Cells up to `B` are exact up to `B`.
* `exactTo_bit`: Bits are exact up to `1`.
* `leads_one`: One step.
* `leads_trans`: One after the other.
* `leads_mono`: A larger bound.
* `leads_right`: The command `>`.
* `leads_left`: The command `<`.
* `leads_inc`: The command `+`.
* `leads_dec`: The command `-`.
* `leads_read`: The command `,`.
* `leads_write`: The command `.`.
* `leads_skip`: A loop that does not start.
* `leads_again`: A loop that starts a round.
* `leads_rights`: Going right by a distance.
* `leads_lefts`: Going left by a distance.
* `leads_scanRight`: Scanning right.
* `leads_scanLeft`: Scanning left.
* `leads_erase`: Clearing ones on the way left.
* `leads_fill`: Reading ones up to a zero.
* `leads_print`: Writing ones up to a zero.
* `block_scanRight`: From the zero of a block to the first cell after its ones.
* `block_scanLeft`: From the last of the ones back to the zero.
* `block_widenInc`: `+` on a block.
* `block_widenDec`: `-` on a block.
* `block_widenRead`: `,` on a block.
* `block_widenWrite`: `.` on a block.
* `spread_update`: Changing a cell changes its block.
* `spread_block`: The tape seen from one of its blocks.
* `widen_append`: Programs are translated piece by piece.
* `small_step`: Steps keep the numbers small.
* `widen_step`: A step becomes at most a fixed number of steps.
* `widen_simulates`: Whole runs, in both directions.
-/

namespace LeanBF

open Function (update)

/-- Cells up to `B` are exact up to `B`. -/
theorem exactTo_capped (B : Nat) : (capped B).ExactTo B where
  incr_eq _ h := Nat.min_eq_left h
  decr_eq _ _ := rfl
  store_eq _ h := Nat.min_eq_left h

/-- Bits are exact up to `1`. -/
theorem exactTo_bit : Cells.bit.ExactTo 1 where
  incr_eq n h := by cases Nat.lt_one_iff.mp h; rfl
  decr_eq n h := by cases Nat.lt_one_iff.mp h; rfl
  store_eq _ h := Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

/-- One configuration leads to another, in at least one and at most `K` steps:
    every run from the second gives a run from the first, and every run from the
    first passes through the second. -/
def Leads (cells : Cells) (K : Nat) (c c' : Program × State) : Prop :=
  ∃ n, 1 ≤ n ∧ n ≤ K ∧ ∀ (t : State) (N : Nat),
    (RunsIn cells N c' t → RunsIn cells (n + N) c t) ∧
    (RunsIn cells N c t → ∃ N', N = n + N' ∧ RunsIn cells N' c' t)

variable {cells : Cells} {K K' : Nat} {c c' c'' : Program × State}

/-- One step. -/
theorem leads_one {p : Program} {s : State} (h : stepWith cells p s = some c') :
    Leads cells 1 (p, s) c' := by
  refine ⟨1, Nat.le_refl 1, Nat.le_refl 1, fun t N => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · rw [Nat.add_comm]; exact .step h hr
  · cases hr with
    | halt => cases h
    | step hst hr => cases h.symm.trans hst; exact ⟨_, Nat.add_comm _ _, hr⟩

/-- One after the other. -/
theorem leads_trans (h : Leads cells K c c') (h' : Leads cells K' c' c'') :
    Leads cells (K + K') c c'' := by
  rcases h with ⟨n, h1, hn, h⟩
  rcases h' with ⟨n', _, hn', h'⟩
  refine ⟨n + n', by omega, by omega, fun t N => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · rw [Nat.add_assoc]; exact (h t _).1 ((h' t N).1 hr)
  · rcases (h t _).2 hr with ⟨N₁, rfl, h₁⟩
    rcases (h' t _).2 h₁ with ⟨N₂, rfl, h₂⟩
    exact ⟨N₂, by omega, h₂⟩

/-- A larger bound. -/
theorem leads_mono (h : Leads cells K c c') (hK : K ≤ K') : Leads cells K' c c' :=
  h.imp fun _ h => ⟨h.1, Nat.le_trans h.2.1 hK, h.2.2⟩

section Commands

variable (q b : Program) (p : Int) (T : Int → Nat) (i o : List Nat)

/-- The command `>`. -/
theorem leads_right : Leads cells 1 (.inc_ptr :: q, ⟨p, T, i, o⟩) (q, ⟨p + 1, T, i, o⟩) :=
  leads_one rfl

/-- The command `<`. -/
theorem leads_left : Leads cells 1 (.dec_ptr :: q, ⟨p, T, i, o⟩) (q, ⟨p - 1, T, i, o⟩) :=
  leads_one rfl

/-- The command `+`. -/
theorem leads_inc {v : Nat} (hv : cells.incr (T p) = v) :
    Leads cells 1 (.inc_val :: q, ⟨p, T, i, o⟩) (q, ⟨p, update T p v, i, o⟩) := by
  refine leads_one (congrArg (fun T => some (q, (⟨p, T, i, o⟩ : State))) (funext fun j => ?_))
  rw [Function.update_apply]
  split_ifs with h
  · rw [h, hv]
  · rfl

/-- The command `-`. -/
theorem leads_dec {v : Nat} (hv : cells.decr (T p) = v) :
    Leads cells 1 (.dec_val :: q, ⟨p, T, i, o⟩) (q, ⟨p, update T p v, i, o⟩) := by
  refine leads_one (congrArg (fun T => some (q, (⟨p, T, i, o⟩ : State))) (funext fun j => ?_))
  rw [Function.update_apply]
  split_ifs with h
  · rw [h, hv]
  · rfl

/-- The command `,`. -/
theorem leads_read {v : Nat} (hv : cells.store (i.headD 0) = v) :
    Leads cells 1 (.read :: q, ⟨p, T, i, o⟩) (q, ⟨p, update T p v, i.tail, o⟩) := by
  refine leads_one (congrArg (fun T => some (q, (⟨p, T, i.tail, o⟩ : State)))
    (funext fun j => ?_))
  rw [Function.update_apply, ← hv]

/-- The command `.`. -/
theorem leads_write : Leads cells 1 (.write :: q, ⟨p, T, i, o⟩) (q, ⟨p, T, i, T p :: o⟩) :=
  leads_one rfl

/-- A loop that does not start. -/
theorem leads_skip (h : T p = 0) :
    Leads cells 1 (.loop b :: q, ⟨p, T, i, o⟩) (q, ⟨p, T, i, o⟩) :=
  leads_one (if_pos h)

/-- A loop that starts a round. -/
theorem leads_again (h : T p ≠ 0) :
    Leads cells 1 (.loop b :: q, ⟨p, T, i, o⟩) (b ++ .loop b :: q, ⟨p, T, i, o⟩) := by
  refine leads_one ((if_neg h).trans ?_)
  rw [List.append_assoc]
  rfl

/-- Going right by a distance. -/
theorem leads_rights : ∀ (n : Nat) (p : Int), Leads cells (n + 1)
    (List.replicate (n + 1) .inc_ptr ++ q, ⟨p, T, i, o⟩) (q, ⟨p + (n + 1 : Nat), T, i, o⟩)
  | 0, p => leads_right q p T i o
  | n + 1, p => by
      have h := leads_trans (leads_right (cells := cells)
        (List.replicate (n + 1) .inc_ptr ++ q) p T i o) (leads_rights n (p + 1))
      rw [show p + 1 + ((n + 1 : Nat) : Int) = p + ((n + 1 + 1 : Nat) : Int) by omega] at h
      exact leads_mono h (by omega)

/-- Going left by a distance. -/
theorem leads_lefts : ∀ (n : Nat) (p : Int), Leads cells (n + 1)
    (List.replicate (n + 1) .dec_ptr ++ q, ⟨p, T, i, o⟩) (q, ⟨p - (n + 1 : Nat), T, i, o⟩)
  | 0, p => leads_left q p T i o
  | n + 1, p => by
      have h := leads_trans (leads_left (cells := cells)
        (List.replicate (n + 1) .dec_ptr ++ q) p T i o) (leads_lefts n (p - 1))
      rw [show p - 1 - ((n + 1 : Nat) : Int) = p - ((n + 1 + 1 : Nat) : Int) by omega] at h
      exact leads_mono h (by omega)

/-- Scanning right. -/
theorem leads_scanRight : ∀ (k : Nat) (p : Int), (∀ j : Int, p ≤ j → j < p + k → T j ≠ 0) →
    T (p + k) = 0 → Leads cells (2 * k + 1) (scanRight :: q, ⟨p, T, i, o⟩)
      (q, ⟨p + k, T, i, o⟩)
  | 0, p, _, h => by
      rw [show p + ((0 : Nat) : Int) = p by omega] at h ⊢
      exact leads_skip q _ p T i o h
  | k + 1, p, h, h' => by
      rw [show p + ((k + 1 : Nat) : Int) = p + 1 + (k : Int) by omega] at h' ⊢
      refine leads_mono (leads_trans (leads_again q _ p T i o (h p (by omega) (by omega))) <|
        leads_trans (leads_right _ p T i o) <|
        leads_scanRight k (p + 1) (fun j _ _ => h j (by omega) (by omega)) h') (by omega)

/-- Scanning left. -/
theorem leads_scanLeft : ∀ (k : Nat) (p : Int), (∀ j : Int, p - k < j → j ≤ p → T j ≠ 0) →
    T (p - k) = 0 → Leads cells (2 * k + 1) (scanLeft :: q, ⟨p, T, i, o⟩)
      (q, ⟨p - k, T, i, o⟩)
  | 0, p, _, h => by
      rw [show p - ((0 : Nat) : Int) = p by omega] at h ⊢
      exact leads_skip q _ p T i o h
  | k + 1, p, h, h' => by
      rw [show p - ((k + 1 : Nat) : Int) = p - 1 - (k : Int) by omega] at h' ⊢
      refine leads_mono (leads_trans (leads_again q _ p T i o (h p (by omega) (by omega))) <|
        leads_trans (leads_left _ p T i o) <|
        leads_scanLeft k (p - 1) (fun j _ _ => h j (by omega) (by omega)) h') (by omega)

end Commands

/-- A block: a zero at `P`, then `v` ones, then zeros up to `B + 2` cells. -/
def block (B : Nat) (P : Int) (v : Nat) (W : Int → Nat) : Int → Nat := fun j =>
  if P ≤ j ∧ j < P + B + 2 then if P < j ∧ j ≤ P + v then 1 else 0 else W j

variable {B v : Nat} (P : Int) (W : Int → Nat) (q : Program) (i o : List Nat)

/-- Clearing ones on the way left. -/
theorem leads_erase (hc : cells.ExactTo 1) : ∀ v ≤ B, Leads cells (3 * v + 1)
    (.loop [.dec_val, .dec_ptr] :: q, ⟨P + v, block B P v W, i, o⟩)
    (q, ⟨P, block B P 0 W, i, o⟩)
  | 0, _ => by
      rw [show P + ((0 : Nat) : Int) = P by omega]
      refine leads_skip _ _ _ _ _ _ ?_
      unfold block
      rw [if_pos (by omega), if_neg (by omega)]
  | v + 1, hv => by
      have h1 : block B P (v + 1) W (P + (v + 1 : Nat)) = 1 := by
        unfold block
        rw [if_pos (by omega), if_pos (by omega)]
      have h2 : update (block B P (v + 1) W) (P + (v + 1 : Nat)) 0 = block B P v W := by
        funext j
        rw [Function.update_apply]
        unfold block
        split_ifs <;> first | rfl | omega
      have h := leads_trans (leads_again q [.dec_val, .dec_ptr] (P + (v + 1 : Nat))
        (block B P (v + 1) W) i o (h1.trans_ne Nat.one_ne_zero)) <|
        leads_trans (leads_dec _ _ _ i o (v := 0)
          ((congrArg cells.decr h1).trans (hc.decr_eq 0 Nat.one_pos))) <|
        leads_left _ _ _ i o
      rw [h2, show P + ((v + 1 : Nat) : Int) - 1 = P + v by omega] at h
      exact leads_mono (leads_trans h (leads_erase hc v (by omega))) (by omega)

/-- Reading ones up to a zero. -/
theorem leads_fill (hc : cells.ExactTo 1) {J : List Nat} (hJ : J.headD 0 = 0) :
    ∀ (k v : Nat), v + k ≤ B → Leads cells (3 * k + 2)
      (.read :: .loop [.inc_ptr, .read] :: q,
        ⟨P + v + 1, block B P v W, List.replicate k 1 ++ J, o⟩)
      (q, ⟨P + (v + k : Nat) + 1, block B P (v + k) W, J.tail, o⟩)
  | 0, v, hv => by
      have h1 : block B P v W (P + v + 1) = 0 := by
        unfold block
        rw [if_pos (by omega), if_neg (by omega)]
      have h := leads_read (cells := cells) (.loop [.inc_ptr, .read] :: q) (P + v + 1)
        (block B P v W) J o (v := 0) (by rw [hJ]; exact hc.store_eq 0 (Nat.zero_le 1))
      rw [Function.update_eq_self_iff.mpr h1.symm] at h
      exact leads_mono (leads_trans h (leads_skip _ _ _ _ _ _ h1)) (by omega)
  | k + 1, v, hv => by
      have h1 : update (block B P v W) (P + v + 1) 1 = block B P (v + 1) W := by
        funext j
        rw [Function.update_apply]
        unfold block
        split_ifs <;> first | rfl | omega
      have h2 : block B P (v + 1) W (P + v + 1) ≠ 0 := by
        unfold block
        rw [if_pos (by omega), if_pos (by omega)]
        exact Nat.one_ne_zero
      have h := leads_read (cells := cells) (.loop [.inc_ptr, .read] :: q) (P + v + 1)
        (block B P v W) (List.replicate (k + 1) 1 ++ J) o
        (v := 1) (by rw [List.replicate_succ]; exact hc.store_eq 1 (Nat.le_refl 1))
      rw [h1] at h
      have h' := leads_trans h (leads_trans (leads_again _ _ _ _ _ _ h2) (leads_right _ _ _ _ _))
      rw [show P + (v : Int) + 1 + 1 = P + (v + 1 : Nat) + 1 by omega] at h'
      have h'' := leads_trans h' (leads_fill hc hJ k (v + 1) (by omega))
      rw [show v + 1 + k = v + (k + 1) by omega] at h''
      exact leads_mono h'' (by omega)

/-- Writing ones up to a zero. -/
theorem leads_print {v : Nat} (hv : v ≤ B) : ∀ (k u : Nat), u + k = v → ∀ o : List Nat,
    Leads cells (3 * k + 1) (.loop [.write, .inc_ptr] :: q, ⟨P + u + 1, block B P v W, i, o⟩)
      (q, ⟨P + v + 1, block B P v W, i, List.replicate k 1 ++ o⟩)
  | 0, u, h, o => by
      cases h
      refine leads_skip _ _ _ _ _ _ ?_
      unfold block
      rw [if_pos (by omega), if_neg (by omega)]
  | k + 1, u, h, o => by
      have h1 : block B P v W (P + u + 1) = 1 := by
        unfold block
        rw [if_pos (by omega), if_pos (by omega)]
      have h' := leads_trans (leads_again (cells := cells) q [.write, .inc_ptr] (P + u + 1)
        (block B P v W) i o (h1.trans_ne Nat.one_ne_zero)) (leads_trans (leads_write _ _ _ _ _)
          (leads_right _ _ _ _ _))
      rw [h1, show P + (u : Int) + 1 + 1 = P + (u + 1 : Nat) + 1 by omega] at h'
      have h'' := leads_trans h' (leads_print hv k (u + 1) (by omega) (1 :: o))
      rw [show List.replicate k 1 ++ 1 :: o = List.replicate (k + 1) 1 ++ o by
        rw [List.replicate_succ', List.append_assoc]; rfl] at h''
      exact leads_mono h'' (by omega)

/-- From the zero of a block to the first cell after its ones. -/
theorem block_scanRight (hv : v ≤ B) : Leads cells (2 * v + 2)
    (.inc_ptr :: scanRight :: q, ⟨P, block B P v W, i, o⟩)
    (q, ⟨P + v + 1, block B P v W, i, o⟩) := by
  have h := leads_trans (leads_right (cells := cells) (scanRight :: q) P (block B P v W) i o)
    (leads_scanRight q (block B P v W) i o v (P + 1) (fun j _ _ => by
      unfold block
      rw [if_pos (by omega), if_pos (by omega)]
      exact Nat.one_ne_zero) (by
      unfold block
      rw [if_pos (by omega), if_neg (by omega)]))
  rw [show P + 1 + (v : Int) = P + v + 1 by omega] at h
  exact leads_mono h (by omega)

/-- From the last of the ones back to the zero. -/
theorem block_scanLeft {u v : Nat} (hu : u ≤ v) (hv : v ≤ B + 1) : Leads cells (2 * u + 1)
    (scanLeft :: q, ⟨P + u, block B P v W, i, o⟩) (q, ⟨P, block B P v W, i, o⟩) := by
  have h := leads_scanLeft (cells := cells) q (block B P v W) i o u (P + u) (fun j _ _ => by
      unfold block
      rw [if_pos (by omega), if_pos (by omega)]
      exact Nat.one_ne_zero) (by
      unfold block
      rw [if_pos (by omega), if_neg (by omega)])
  rwa [show P + (u : Int) - u = P by omega] at h

/-- `+` on a block. -/
theorem block_widenInc (hc : cells.ExactTo 1) (hv : v ≤ B) : Leads cells (6 * B + 20)
    (widenInc B ++ q, ⟨P, block B P v W, i, o⟩)
    (q, ⟨P, block B P (min (v + 1) B) W, i, o⟩) := by
  have h1 : block B P v W (P + v + 1) = 0 := by
    unfold block
    rw [if_pos (by omega), if_neg (by omega)]
  have h2 : update (block B P v W) (P + v + 1) 1 = block B P (v + 1) W := by
    funext j
    rw [Function.update_apply]
    unfold block
    split_ifs <;> first | rfl | omega
  let r : Program := List.replicate (B + 1) .inc_ptr ++
    (.loop [.dec_val] :: (List.replicate (B + 1) .dec_ptr ++ q))
  have hprog : widenInc B ++ q =
      .inc_ptr :: scanRight :: .inc_val :: .dec_ptr :: scanLeft :: r := by
    unfold widenInc
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append,
      List.cons_append, List.append_assoc]
    rfl
  rw [hprog]
  have ha := leads_trans (block_scanRight (cells := cells) P W
    (.inc_val :: .dec_ptr :: scanLeft :: r) i o hv)
    (leads_trans (leads_inc _ _ _ i o (v := 1)
      ((congrArg cells.incr h1).trans (hc.incr_eq 0 Nat.one_pos)))
      (leads_left _ _ _ i o))
  rw [h2, show P + (v : Int) + 1 - 1 = P + v by omega] at ha
  have hb := leads_trans ha (leads_trans
    (block_scanLeft P W r i o (Nat.le_succ v) (Nat.succ_le_succ hv))
    (leads_rights _ _ i o B P))
  have hclear : Leads cells 3 (.loop [.dec_val] :: (List.replicate (B + 1) .dec_ptr ++ q),
      ⟨P + (B + 1 : Nat), block B P (v + 1) W, i, o⟩)
      (List.replicate (B + 1) .dec_ptr ++ q,
        ⟨P + (B + 1 : Nat), block B P (min (v + 1) B) W, i, o⟩) := by
    by_cases hfull : v = B
    · have h3 : block B P (v + 1) W (P + (B + 1 : Nat)) = 1 := by
        unfold block
        rw [if_pos (by omega), if_pos (by omega)]
      have h4 : update (block B P (v + 1) W) (P + (B + 1 : Nat)) 0 =
          block B P (min (v + 1) B) W := by
        funext j
        rw [Function.update_apply]
        unfold block
        split_ifs <;> first | rfl | omega
      have h := leads_trans (leads_again (cells := cells)
        (List.replicate (B + 1) .dec_ptr ++ q) [.dec_val] (P + (B + 1 : Nat))
        (block B P (v + 1) W) i o (h3.trans_ne Nat.one_ne_zero))
        (leads_dec _ _ _ i o (v := 0)
          ((congrArg cells.decr h3).trans (hc.decr_eq 0 Nat.one_pos)))
      rw [h4] at h
      refine leads_trans h (leads_skip _ _ _ _ _ _ ?_)
      unfold block
      rw [if_pos (by omega), if_neg (by omega)]
    · rw [Nat.min_eq_left (by omega)]
      refine leads_mono (leads_skip _ _ _ _ _ _ ?_) (by omega)
      unfold block
      rw [if_pos (by omega), if_neg (by omega)]
  have hd := leads_trans hb (leads_trans hclear (leads_lefts q _ i o B _))
  rw [show P + ((B + 1 : Nat) : Int) - ((B + 1 : Nat) : Int) = P by omega] at hd
  exact leads_mono hd (by omega)

/-- `-` on a block. -/
theorem block_widenDec (hc : cells.ExactTo 1) (hv : v ≤ B) : Leads cells (6 * B + 20)
    (widenDec ++ q, ⟨P, block B P v W, i, o⟩) (q, ⟨P, block B P (v - 1) W, i, o⟩) := by
  have ha := leads_trans (block_scanRight (cells := cells) P W
    (.dec_ptr :: .loop [.dec_val, .dec_ptr, scanLeft] :: q) i o hv) (leads_left _ _ _ i o)
  rw [show P + (v : Int) + 1 - 1 = P + v by omega] at ha
  have hzero : ∀ u ≤ B, block B P u W P = 0 := fun u hu => by
    unfold block
    rw [if_pos (by omega), if_neg (by omega)]
  cases v with
  | zero =>
      rw [show P + ((0 : Nat) : Int) = P by omega] at ha
      exact leads_mono (leads_trans ha (leads_skip _ _ _ _ _ _ (hzero 0 hv))) (by omega)
  | succ v =>
      have h1 : block B P (v + 1) W (P + (v + 1 : Nat)) = 1 := by
        unfold block
        rw [if_pos (by omega), if_pos (by omega)]
      have h2 : update (block B P (v + 1) W) (P + (v + 1 : Nat)) 0 = block B P v W := by
        funext j
        rw [Function.update_apply]
        unfold block
        split_ifs <;> first | rfl | omega
      have h := leads_trans (leads_again (cells := cells) q [.dec_val, .dec_ptr, scanLeft]
        (P + (v + 1 : Nat)) (block B P (v + 1) W) i o (h1.trans_ne Nat.one_ne_zero)) <|
        leads_trans (leads_dec _ _ _ i o (v := 0)
          ((congrArg cells.decr h1).trans (hc.decr_eq 0 Nat.one_pos))) <|
        leads_left _ _ _ i o
      rw [h2, show P + ((v + 1 : Nat) : Int) - 1 = P + v by omega] at h
      exact leads_mono (leads_trans ha <| leads_trans h <| leads_trans
        (block_scanLeft P W _ i o (Nat.le_refl v) (by omega))
        (leads_skip _ _ _ _ _ _ (hzero v (by omega)))) (by omega)

/-- `,` on a block. -/
theorem block_widenRead (hc : cells.ExactTo 1) (hv : v ≤ B) {k : Nat} (hk : k ≤ B)
    {J : List Nat} (hJ : J.headD 0 = 0) : Leads cells (10 * B + 20)
    (widenRead ++ q, ⟨P, block B P v W, List.replicate k 1 ++ J, o⟩)
    (q, ⟨P, block B P k W, J.tail, o⟩) := by
  let I := List.replicate k 1 ++ J
  have ha := leads_trans (block_scanRight (cells := cells) P W
    (.dec_ptr :: .loop [.dec_val, .dec_ptr] :: .inc_ptr :: .read :: .loop [.inc_ptr, .read] ::
      .dec_ptr :: scanLeft :: q) I o hv) (leads_left _ _ _ I o)
  rw [show P + (v : Int) + 1 - 1 = P + v by omega] at ha
  have hb := leads_trans ha (leads_trans (leads_erase P W _ I o hc v hv) (leads_right _ _ _ I o))
  have hfill := leads_fill (cells := cells) (B := B) P W (.dec_ptr :: scanLeft :: q) o hc hJ k 0
    (by omega)
  rw [Nat.zero_add, show P + ((0 : Nat) : Int) + 1 = P + 1 by omega] at hfill
  have hd := leads_trans hb (leads_trans hfill (leads_left _ _ _ _ o))
  rw [show P + (k : Int) + 1 - 1 = P + k by omega] at hd
  exact leads_mono (leads_trans hd (block_scanLeft P W q _ o (Nat.le_refl k) (by omega)))
    (by omega)

/-- `.` on a block. -/
theorem block_widenWrite (hv : v ≤ B) : Leads cells (6 * B + 20)
    (widenWrite ++ q, ⟨P, block B P v W, i, o⟩)
    (q, ⟨P, block B P v W, i, 0 :: (List.replicate v 1 ++ o)⟩) := by
  have ha := leads_print (cells := cells) P W (.write :: .dec_ptr :: scanLeft :: q) i hv v 0
    (Nat.zero_add v) o
  rw [show P + ((0 : Nat) : Int) + 1 = P + 1 by omega] at ha
  have h0 : block B P v W (P + v + 1) = 0 := by
    unfold block
    rw [if_pos (by omega), if_neg (by omega)]
  have hb := leads_trans (leads_right _ _ _ i o) (leads_trans ha (leads_trans
    (leads_write _ _ _ i _) (leads_left _ _ _ i _)))
  rw [h0, show P + (v : Int) + 1 - 1 = P + v by omega] at hb
  exact leads_mono (leads_trans hb (block_scanLeft P W q i _ (Nat.le_refl v) (by omega)))
    (by omega)

/-- The tape with a block for every cell. -/
def spread (B : Nat) (T : Int → Nat) : Int → Nat := fun j =>
  if 0 < j % (B + 2) ∧ j % (B + 2) ≤ T (j / (B + 2)) then 1 else 0

/-- Changing a cell changes its block. -/
theorem spread_update (T : Int → Nat) (p : Int) (v : Nat) :
    spread B (update T p v) = block B ((B + 2) * p) v (spread B T) := by
  funext j
  have hw : (0 : Int) < B + 2 := by omega
  have hdiv := Int.emod_add_mul_ediv j (B + 2)
  have hnn := Int.emod_nonneg j (by omega : (B + 2 : Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos j hw
  unfold spread block
  rw [Function.update_apply]
  by_cases hj : j / (B + 2) = p
  · subst hj
    rw [if_pos rfl, if_pos (show (B + 2 : Int) * (j / (B + 2)) ≤ j ∧
      j < (B + 2) * (j / (B + 2)) + B + 2 by omega)]
    exact if_congr (by omega) rfl rfl
  · rw [if_neg hj, if_neg (show ¬((B + 2 : Int) * p ≤ j ∧ j < (B + 2) * p + B + 2) from ?_)]
    rintro ⟨h1, h2⟩
    apply hj
    refine ((Int.ediv_emod_unique (r := j - (B + 2) * p) hw).mpr ⟨?_, ?_, ?_⟩).1 <;> omega

/-- The tape seen from one of its blocks. -/
theorem spread_block (T : Int → Nat) (p : Int) :
    spread B T = block B ((B + 2) * p) (T p) (spread B T) := by
  rw [← spread_update, Function.update_eq_self]

/-- The state that belongs to a state. The output is kept backwards. -/
def packed (B : Nat) (s : State) : State :=
  ⟨(B + 2) * s.ptr, spread B s.tape, toBits s.input,
    s.output.flatMap fun n => 0 :: List.replicate n 1⟩

/-- The cells and the input hold at most `B`. -/
def Small (B : Nat) (s : State) : Prop := (∀ j, s.tape j ≤ B) ∧ ∀ x ∈ s.input, x ≤ B

/-- Programs are translated piece by piece. -/
theorem widen_append (B : Nat) : ∀ p q : Program, widen B (p ++ q) = widen B p ++ widen B q
  | [], q => by rw [widen]; rfl
  | c :: p, q => by
      rw [List.cons_append, widen, widen, widen_append B p q, List.append_assoc]

/-- Steps keep the numbers small. -/
theorem small_step {p p' : Program} {s s' : State} (hs : Small B s)
    (h : stepWith (capped B) p s = some (p', s')) : Small B s' := by
  have hcell : ∀ f : Nat → Nat, (∀ n ≤ B, f n ≤ B) → Small B (s.modifyCell f) :=
    fun f hf => ⟨fun j => by
      change (if j = s.ptr then f (s.tape j) else s.tape j) ≤ B
      split_ifs
      · exact hf _ (hs.1 j)
      · exact hs.1 j, hs.2⟩
  rcases p with _ | ⟨c, rest⟩
  · cases h
  · cases c with
    | inc_ptr | dec_ptr | write => cases h; exact hs
    | inc_val => cases h; exact hcell _ fun n _ => Nat.min_le_right _ _
    | dec_val => cases h; exact hcell _ fun n hn => Nat.le_trans (Nat.sub_le n 1) hn
    | read =>
        cases h
        refine ⟨fun j => ?_, fun x hx => hs.2 x (List.mem_of_mem_tail hx)⟩
        change (if j = s.ptr then min (s.input.headD 0) B else s.tape j) ≤ B
        split_ifs
        · exact Nat.min_le_right _ _
        · exact hs.1 j
    | loop b =>
        by_cases h0 : s.currentVal = 0
        · cases (if_pos h0).symm.trans h; exact hs
        · cases (if_neg h0).symm.trans h; exact hs

/-- A step becomes at most a fixed number of steps. -/
theorem widen_step (hc : cells.ExactTo 1) {p p' : Program} {s s' : State} (hs : Small B s)
    (h : stepWith (capped B) p s = some (p', s')) :
    Leads cells (10 * B + 20) (widen B p, packed B s) (widen B p', packed B s') := by
  rcases s with ⟨x, T, i, o⟩
  have hT : T x ≤ B := hs.1 x
  -- Changing the cell under the pointer.
  have hcell : ∀ (v : Nat) (i' o' : List Nat), packed B ⟨x, update T x v, i', o'⟩ =
      ⟨(B + 2) * x, block B ((B + 2) * x) v (spread B T), toBits i',
        o'.flatMap fun n => 0 :: List.replicate n 1⟩ := fun v i' o' =>
    congrArg (fun T => State.mk _ T _ _) (spread_update T x v)
  have hself : packed B ⟨x, T, i, o⟩ = ⟨(B + 2) * x, block B ((B + 2) * x) (T x) (spread B T),
      toBits i, o.flatMap fun n => 0 :: List.replicate n 1⟩ :=
    congrArg (fun T => State.mk _ T _ _) (spread_block T x)
  have hmodify : ∀ f : Nat → Nat, (⟨x, T, i, o⟩ : State).modifyCell f =
      ⟨x, update T x (f (T x)), i, o⟩ := fun f =>
    congrArg (fun T => State.mk x T i o) (funext fun j => by
      rw [Function.update_apply]
      split_ifs with hj
      · rw [hj]
      · rfl)
  rcases p with _ | ⟨c, rest⟩
  · cases h
  · rw [widen]
    cases c with
    | inc_ptr =>
        cases h
        have h := leads_rights (cells := cells) (widen B p') (spread B T) (toBits i)
          (o.flatMap fun n => 0 :: List.replicate n 1) (B + 1) ((B + 2) * x)
        rw [show ((B : Int) + 2) * x + ((B + 1 + 1 : Nat) : Int) = (B + 2) * (x + 1) by
          rw [Int.mul_add, Int.mul_one]; omega] at h
        rw [widenOne]
        exact leads_mono h (by omega)
    | dec_ptr =>
        cases h
        have h := leads_lefts (cells := cells) (widen B p') (spread B T) (toBits i)
          (o.flatMap fun n => 0 :: List.replicate n 1) (B + 1) ((B + 2) * x)
        rw [show ((B : Int) + 2) * x - ((B + 1 + 1 : Nat) : Int) = (B + 2) * (x - 1) by
          rw [Int.mul_sub, Int.mul_one]; omega] at h
        rw [widenOne]
        exact leads_mono h (by omega)
    | inc_val =>
        cases h
        rw [widenOne, hmodify, hcell, hself]
        exact leads_mono (block_widenInc _ _ _ _ _ hc hT) (by omega)
    | dec_val =>
        cases h
        rw [widenOne, hmodify, hcell, hself]
        exact leads_mono (block_widenDec _ _ _ _ _ hc hT) (by omega)
    | write =>
        cases h
        rw [widenOne]
        change Leads cells _ _ (_, packed B ⟨x, T, i, T x :: o⟩)
        have h := block_widenWrite (cells := cells) ((B + 2) * x) (spread B T) (widen B p')
          (toBits i) (o.flatMap fun n => 0 :: List.replicate n 1) hT
        rw [← spread_block] at h
        exact leads_mono h (by omega)
    | read =>
        cases h
        have hstate : ({ (⟨x, T, i, o⟩ : State) with
            tape := fun j => if j = x then min (i.headD 0) B else T j
            input := i.tail } : State) = ⟨x, update T x (min (i.headD 0) B), i.tail, o⟩ :=
          congrArg (fun T => State.mk x T i.tail o)
            (funext fun j => (Function.update_apply T x _ j).symm)
        change Leads cells _ _ (_, packed B { (⟨x, T, i, o⟩ : State) with
            tape := fun j => if j = x then min (i.headD 0) B else T j
            input := i.tail })
        rw [widenOne, hstate, hcell, hself]
        cases i with
        | nil =>
            have h := block_widenRead (cells := cells) ((B + 2) * x) (spread B T) (widen B p')
              (o.flatMap fun n => 0 :: List.replicate n 1) hc hT (Nat.zero_le B) (J := []) rfl
            rwa [← Nat.zero_min B] at h
        | cons a i =>
            have ha : a ≤ B := hs.2 a List.mem_cons_self
            have h := block_widenRead (cells := cells) ((B + 2) * x) (spread B T) (widen B p')
              (o.flatMap fun n => 0 :: List.replicate n 1) hc hT ha (J := 0 :: toBits i) rfl
            rw [show toBits (a :: i) = List.replicate a 1 ++ 0 :: toBits i by
              unfold toBits; rw [List.flatMap_cons, List.append_assoc]; rfl]
            have hmin : min ((a :: i).headD 0) B = a := Nat.min_eq_left ha
            rwa [hmin]
    | loop b =>
        have hsee : spread B T ((B + 2) * x + 1) = if T x = 0 then 0 else 1 := by
          rw [spread_block T x]
          unfold block
          rw [if_pos (by omega)]
          split_ifs <;> first | rfl | omega
        rw [widenOne]
        have hstart := leads_right (cells := cells)
          (.loop (.dec_ptr :: (widen B b ++ [.inc_ptr])) :: .dec_ptr :: widen B rest)
          ((B + 2) * x) (spread B T) (toBits i) (o.flatMap fun n => 0 :: List.replicate n 1)
        have hback : ((B : Int) + 2) * x + 1 - 1 = (B + 2) * x := by omega
        by_cases h0 : T x = 0
        · cases (if_pos h0).symm.trans h
          rw [if_pos h0] at hsee
          have h := leads_trans hstart (leads_trans (leads_skip _ _ _ _ _ _ hsee)
            (leads_left _ _ _ _ _))
          rw [hback] at h
          exact leads_mono h (by omega)
        · cases (if_neg h0).symm.trans h
          rw [if_neg h0] at hsee
          have h := leads_trans hstart (leads_trans
            (leads_again _ _ _ _ _ _ (hsee.trans_ne Nat.one_ne_zero)) (leads_left _ _ _ _ _))
          rw [hback] at h
          rw [widen_append, widen_append, widen, widenOne, widen, List.append_nil]
          have hassoc : ∀ (u w : Program) (c d : Instruction),
              u.append (c :: d :: w) = (u ++ [c, d]) ++ w := fun u w c d =>
            (List.append_assoc u [c, d] w).symm
          have hloop := hassoc (widen B b ++ [.inc_ptr]) (widen B rest)
            (.loop (.dec_ptr :: (widen B b ++ [.inc_ptr]))) .dec_ptr
          rw [List.append_assoc (widen B b)] at hloop
          rw [hloop] at h
          exact leads_mono h (by omega)

/-- What a program does with cells up to `B`, its translation does with cells of any
    size, in at most a constant times as many steps. It also halts only when the
    program does. -/
theorem widen_simulates (hc : cells.ExactTo 1) (B : Nat) (p : Program) {s : State}
    (hs : Small B s) :
    (∀ N t, RunsIn (capped B) N (p, s) t →
      ∃ N' ≤ (10 * B + 20) * N, RunsIn cells N' (widen B p, packed B s) (packed B t)) ∧
    ∀ N t', RunsIn cells N (widen B p, packed B s) t' →
      ∃ n ≤ N, ∃ t, RunsIn (capped B) n (p, s) t ∧ t' = packed B t := by
  constructor
  · intro N t h
    generalize hx : (p, s) = c at h
    induction h generalizing p s with
    | halt s => cases hx; exact ⟨0, Nat.zero_le _, by rw [widen]; exact .halt _⟩
    | @step n p s c t hst _ ih =>
        cases hx
        rcases widen_step hc hs hst with ⟨k, _, hk, hrun⟩
        rcases ih c.1 (small_step hs hst) rfl with ⟨N', hN', h'⟩
        refine ⟨k + N', ?_, (hrun _ _).1 h'⟩
        rw [Nat.mul_succ]
        omega
  · intro N
    induction N using Nat.strong_induction_on generalizing p s with
    | _ N ih =>
        intro t' h
        cases hst : stepWith (capped B) p s with
        | none =>
            rcases p with _ | ⟨c, rest⟩
            · rw [widen] at h
              cases h with
              | halt => exact ⟨0, Nat.zero_le _, s, .halt s, rfl⟩
              | step h _ => cases h
            · cases c with
              | loop b =>
                  by_cases h0 : s.currentVal = 0
                  · cases (if_pos h0).symm.trans hst
                  · cases (if_neg h0).symm.trans hst
              | _ => cases hst
        | some c =>
            rcases widen_step hc hs hst with ⟨k, hk, _, hrun⟩
            rcases (hrun _ _).2 h with ⟨N', rfl, h'⟩
            rcases ih N' (by omega) c.1 (small_step hs hst) t' h' with ⟨n, hn, t, ht, he⟩
            exact ⟨n + 1, by omega, t, .step hst ht, he⟩

end LeanBF
