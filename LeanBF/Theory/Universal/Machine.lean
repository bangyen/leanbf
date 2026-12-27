/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Theory.Universal.Search

/-!
# The Universal Register Machine

Assembling the search: a single program that runs an arbitrary code on an
arbitrary input, halting exactly when that code does.

Everything the machine needs is in place. `primrec_builds` supplies a
fragment for the step-bounded evaluator, `searchTail` decides whether to
raise the bound or stop, and `pairVar_effect` packs the bound together with
the argument. What remains is to put the three in one program and say what
the whole thing does.

The program is stated for one `Nat.Partrec` function at a time. The
evaluator is `evalnAt c`, with the function's code `c` already chosen, and
the passes of the loop are proved for any evaluator at all. A universal
machine is then nothing extra: running a code on an argument is itself
`Nat.Partrec` (`partrec_evalPacked`), so it is one of the functions
`machine_computes` covers.

The layout is a loop with the head at address zero:

* `[0, 51)`: the pairing fragment, building `Nat.pair k m` in `arg`.
* `[51, 51 + n)`: the evaluator's fragment, reading `arg` into `res`.
* `[51 + n, 51 + n + 6)`: `searchTail`, which either returns to zero with
  the bound raised or leaves with the answer.
* `[57 + n, 57 + n + 5)`: `finishFrag`, which clears what the loop left
  behind, moves the answer to register zero, and halts.

Six named registers sit below the scratch region: `m` holds the packed code
and input for the whole run, `k` the current bound, `arg` the evaluator's
argument, `res` its result, `out` the answer, and `blk` a register the loop
never touches, which the tail's unconditional return jumps on.

`loopState` is the state at the top of an iteration, and the two probe
lemmas say what one pass does. Because the calling conventions all restore
what they borrow — `pairVar_effect` puts its operands back, `Computes`
restores the scratch, and the tail clears `arg` — `loopState (j + 1)` is
literally `loopState j` with the bound raised. That exactness is what lets
the two directions be short.

Forward, the bound is `Nat.find` on the predicate the evaluator decides:
below it every pass retries, and at it the tail stops. Backward is the
direction that needed the trace slice. A machine could in principle halt
somewhere other than the success branch, and no forward lemma rules that
out. `no_runsTo_of_diverges` does, without any case analysis: the step
relation is a function, so exhibiting one infinite path out of the start
state is enough to say the machine never stops, however it might otherwise
have tried to.

The finish is there for the layers below. They pack the whole register file
into one number, so an answer sitting beside a leftover bound and argument
would come out as one factor among several. With every other register clear,
the packed value is `2 ^ x` and nothing else.

## Main definitions

* `headFrag`: The pairing fragment that assembles the evaluator's argument.
* `finishFrag`: Clears the leftovers and moves the answer to register zero.
* `searchProg`: The whole program, for a given evaluator fragment.
* `loopState`: The machine at the top of an iteration.
* `resultRegs`: The register file holding an answer and nothing else.

## Theorems

* `headFrag_length`: The head occupies fifty-one slots.
* `headFrag_effect`: The head packs the bound with the run's argument.
* `finishFrag_effect`: The finish halts with the answer in register zero.
* `searchProg_embeddedAt_tail`: The tail sits past the head and evaluator.
* `searchProg_embeddedAt_finish`: The finish sits past the tail.
* `probe_eval`: One pass, up to the tail's test.
* `probe_retry`: A bound too small returns to the head with it raised.
* `probe_stop`: A bound that works halts holding the answer alone.
* `probe_reaches`: Chaining retries below the first bound that works.
* `searchProg_runsTo_of_mem`: A code that returns a value makes the machine
  halt holding it.
* `searchProg_halts_of_dom`: A code that halts makes the machine halt.
* `loopState_ne_succ`: Consecutive iterations differ.
* `searchProg_dom_of_halts`: The machine halting makes the code halt.
* `exists_evalFrag`: An evaluator's fragment, placed where the loop wants it.
* `machine_computes`: A register machine for every `Nat.Partrec` function.
* `partrec_evalPacked`: Running a code on an argument is `Nat.Partrec`.
* `universal_machine`: A single program whose halting decides any code's.
-/

namespace LeanBF

namespace Register

open Nat.Partrec

/-- The head of the loop: pair the current bound with the run's fixed
    argument, leaving both operands alone. Its working block is `[6, 14)`,
    which is why the scratch region starts at `6`. -/
def headFrag : Program := pairFrag 1 0 2 6 0 51

theorem headFrag_length : headFrag.length = 51 := pairFrag_length _ _ _ _ _ _

/-- The head packs the bound with the run's argument. The registers below
    the scratch other than `arg` are untouched, which is what carries the
    bound, the argument and the answer across the head each pass. -/
theorem headFrag_effect (p : Program) (hemb : EmbeddedAt p 0 headFrag) :
    ∀ (s : State), s.pc = 0 → s.regs 2 = 0 → (∀ j, j < 8 → s.regs (6 + j) = 0) →
      ∃ s', Reaches p s s' ∧ s'.pc = 51 ∧
        s'.regs 2 = Nat.pair (s.regs 1) (s.regs 0) ∧
        (∀ j, j < 8 → s'.regs (6 + j) = 0) ∧
        ∀ q, q ≠ 2 → (q < 6 ∨ 14 ≤ q) → s'.regs q = s.regs q := by
  intro s hpc hout hz
  rcases pairVar_effect p 1 0 2 6 0 51 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hemb s hpc hout hz with
    ⟨s', hr, hpc', hA, hB, hO, hZ, hFr⟩
  refine ⟨s', hr, hpc', hO, hZ, ?_⟩
  intro q hq2 hq
  by_cases hq1 : q = 1
  · rw [hq1, hA]
  · by_cases hq0 : q = 0
    · rw [hq0, hB]
    · exact hFr q hq1 hq0 hq2 hq

/-- The finish: clear the argument and the bound, then move the answer from
    `out` to register zero. -/
def finishFrag (base : Nat) : Program :=
  [Instruction.jzdec 0 (base + 1) base,
   Instruction.jzdec 1 (base + 2) (base + 1),
   Instruction.jzdec 4 (base + 4) (base + 3),
   Instruction.inc 0 (base + 2),
   Instruction.halt]

/-- The register file holding `x` in register zero and nothing elsewhere. -/
def resultRegs (x : Nat) : Nat → Nat := fun i => if i = 0 then x else 0

/-- From a file whose only non-zero registers are the argument, the bound and
    the answer, the finish halts holding the answer alone. -/
theorem finishFrag_effect (p : Program) (base : Nat) (hemb : EmbeddedAt p base (finishFrag base))
    (s : State) (hpc : s.pc = base) (hz : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 4 → s.regs r = 0) :
    ∃ t, RunsTo p s t ∧ t.regs = resultRegs (s.regs 4) := by
  have hg := embeddedAt_get p base _ hemb
  have h0 := clear_reaches p 0 base (base + 1)
    (by simpa only [Nat.add_zero] using hg 0 _ rfl) (s.regs 0) s hpc rfl
  set s1 : State := { pc := base + 1, regs := fun i => if i = 0 then 0 else s.regs i } with hs1
  have h1 := clear_reaches p 1 (base + 1) (base + 2) (hg 1 _ rfl) (s1.regs 1) s1 rfl rfl
  set s2 : State := { pc := base + 2, regs := fun i => if i = 1 then 0 else s1.regs i } with hs2
  have h2 := drain_reaches p 4 0 (base + 2) (base + 4) (by omega) (hg 2 _ rfl) (hg 3 _ rfl)
    (s2.regs 4) s2 rfl rfl
  refine ⟨drained 4 0 (base + 4) (s2.regs 4) s2,
    runsTo_of_reaches_halt p _ _ (reaches_trans h0 (reaches_trans h1 h2))
      (Or.inl (hg 4 _ rfl)), funext fun r => ?_⟩
  have h4 : s2.regs 4 = s.regs 4 := rfl
  have h00 : s2.regs 0 = 0 := rfl
  simp only [drained, resultRegs, h4, h00, Nat.zero_add]
  by_cases hr4 : r = 4
  · rw [if_pos hr4, if_neg (by omega)]
  · rw [if_neg hr4]
    by_cases hr0 : r = 0
    · rw [if_pos hr0, if_pos hr0]
    · rw [if_neg hr0, if_neg hr0]
      simp only [hs2, hs1, if_neg hr0]
      by_cases hr1 : r = 1
      · rw [if_pos hr1]
      · rw [if_neg hr1]
        exact hz r hr0 hr1 hr4

/-- The whole program: the head, an evaluator fragment, the tail, and the
    finish. The evaluator's fragment is a parameter because it only exists inside the
    proof of `evalnPacked_regComputable`, `Builds` being an existential. -/
def searchProg (ev : Program) : Program :=
  headFrag ++ ev ++
    (searchTail 4 1 2 3 5 0 (51 + ev.length) ++ finishFrag (51 + ev.length + 6))

/-- The machine at the top of an iteration: the head's address, the run's
    argument in `m`, the bound in `k`, and everything else clear. -/
def loopState (m j : Nat) : State :=
  { pc := 0, regs := fun i => if i = 0 then m else if i = 1 then j else 0 }

/-- One pass of the loop, up to the tail's test. The head packs the bound
    with the argument, the evaluator's fragment consumes it, and the machine
    stands at the tail with the encoded result in `res`. -/
theorem probe_eval (F : Nat → Nat) (ev : Program) (hi : Nat) (hhi : 14 ≤ hi)
    (hev : ∀ (p : Program), EmbeddedAt p 51 ev →
      Computes p 51 (51 + ev.length) 2 3 6 hi F)
    (m j : Nat) :
    ∃ s', Reaches (searchProg ev) (loopState m j) s' ∧ s'.pc = 51 + ev.length ∧
      s'.regs 3 = F (Nat.pair j m) ∧ s'.regs 0 = m ∧ s'.regs 1 = j ∧
      s'.regs 4 = 0 ∧ s'.regs 5 = 0 ∧ (∀ r, 6 ≤ r → r < hi → s'.regs r = 0) ∧
      ∀ r, r ≠ 2 → hi ≤ r → s'.regs r = (loopState m j).regs r := by
  set p : Program := searchProg ev with hp
  have hself : EmbeddedAt p 0 p := fun j _ => by rw [Nat.zero_add]
  have hsplit : EmbeddedAt p 0 (headFrag ++ ev) := by
    rw [hp, searchProg] at hself
    exact embeddedAt_append_left p 0 _ _ hself
  have hembH : EmbeddedAt p 0 headFrag := embeddedAt_append_left p 0 _ _ hsplit
  have hembE : EmbeddedAt p 51 ev := by
    have h := embeddedAt_append_right p 0 headFrag ev hsplit
    rwa [Nat.zero_add, headFrag_length] at h
  -- The head packs the bound with the run's argument.
  rcases headFrag_effect p hembH (loopState m j) rfl
    (by simp only [loopState]; rw [if_neg (by omega), if_neg (by omega)])
    (fun q hq => by simp only [loopState]; rw [if_neg (by omega), if_neg (by omega)]) with
    ⟨s1, hr1, hpc1, hO1, hZ1, hFr1⟩
  -- The scratch above the head's block was never touched, so it is still clear.
  have hz1 : ∀ r, 6 ≤ r → r < hi → s1.regs r = 0 := by
    intro r h6 hrhi
    by_cases hr14 : r < 14
    · have := hZ1 (r - 6) (by omega)
      rwa [show 6 + (r - 6) = r by omega] at this
    · rw [hFr1 r (by omega) (Or.inr (by omega))]
      simp only [loopState]
      rw [if_neg (by omega), if_neg (by omega)]
  rcases hev p hembE s1 hpc1
    (by rw [hFr1 3 (by omega) (Or.inl (by omega))]
        simp only [loopState]
        rw [if_neg (by omega), if_neg (by omega)]) hz1 with
    ⟨s2, hr2, hpc2, hV2, hI2, hZ2, hFr2⟩
  refine ⟨s2, reaches_trans hr1 hr2, hpc2, ?_, ?_, ?_, ?_, ?_, hZ2, ?_⟩
  · have harg : s1.regs 2 = Nat.pair j m := by
      rw [hO1]
      simp only [loopState, if_neg (by omega : (1 : Nat) ≠ 0), if_pos trivial]
    rw [hV2, harg]
  · rw [hFr2 0 (by omega) (Or.inl (by omega)), hFr1 0 (by omega) (Or.inl (by omega))]
    simp only [loopState, if_pos trivial]
  · rw [hFr2 1 (by omega) (Or.inl (by omega)), hFr1 1 (by omega) (Or.inl (by omega))]
    simp only [loopState, if_neg (by omega : (1 : Nat) ≠ 0), if_pos trivial]
  · rw [hFr2 4 (by omega) (Or.inl (by omega)), hFr1 4 (by omega) (Or.inl (by omega))]
    simp only [loopState]
    rw [if_neg (by omega), if_neg (by omega)]
  · rw [hFr2 5 (by omega) (Or.inl (by omega)), hFr1 5 (by omega) (Or.inl (by omega))]
    simp only [loopState]
    rw [if_neg (by omega), if_neg (by omega)]
  · intro r hr2' hrhi
    rw [hFr2 r (by omega) (Or.inr hrhi), hFr1 r hr2' (Or.inr (by omega))]

/-- The tail is embedded where the head and the evaluator leave off. -/
theorem searchProg_embeddedAt_tail (ev : Program) :
    EmbeddedAt (searchProg ev) (51 + ev.length)
      (searchTail 4 1 2 3 5 0 (51 + ev.length)) := by
  have hself : EmbeddedAt (searchProg ev) 0 (searchProg ev) := fun j _ => by rw [Nat.zero_add]
  rw [searchProg] at hself
  have h := embeddedAt_append_right (searchProg ev) 0 (headFrag ++ ev) _ hself
  rw [Nat.zero_add, List.length_append, headFrag_length] at h
  exact embeddedAt_append_left _ _ _ _ h

/-- The finish is embedded where the tail leaves off. -/
theorem searchProg_embeddedAt_finish (ev : Program) :
    EmbeddedAt (searchProg ev) (51 + ev.length + 6) (finishFrag (51 + ev.length + 6)) := by
  have hself : EmbeddedAt (searchProg ev) 0 (searchProg ev) := fun j _ => by rw [Nat.zero_add]
  rw [searchProg] at hself
  have h := embeddedAt_append_right (searchProg ev) 0 (headFrag ++ ev) _ hself
  rw [Nat.zero_add, List.length_append, headFrag_length] at h
  exact embeddedAt_append_right _ _ _ _ h

/-- A bound too small: the machine returns to the head with the bound raised
    and everything else exactly as it was. The next state is `loopState`
    again, not merely something resembling it — each fragment restores what
    it borrowed, so the loop's invariant is an equality rather than a
    conjunction of clauses. -/
theorem probe_retry (F : Nat → Nat) (ev : Program) (hi : Nat) (hhi : 14 ≤ hi)
    (hev : ∀ (p : Program), EmbeddedAt p 51 ev →
      Computes p 51 (51 + ev.length) 2 3 6 hi F)
    (m j : Nat) (hzero : F (Nat.pair j m) = 0) :
    Reaches (searchProg ev) (loopState m j) (loopState m (j + 1)) := by
  rcases probe_eval F ev hi hhi hev m j with
    ⟨s1, hr1, hpc1, hres, hm, hk, hout, hblk, hz, hFrHi⟩
  rcases searchTail_retry (searchProg ev) 4 1 2 3 5 0 (51 + ev.length)
    (by omega) (by omega) (by omega) (by omega)
    (searchProg_embeddedAt_tail ev) s1 hpc1 (by rw [hres, hzero]) hblk with
    ⟨s2, hr2, hpc2, harg2, hk2, hFr2⟩
  -- The next state is the same one, with the bound raised.
  have hs2 : s2 = loopState m (j + 1) := by
    refine State.ext hpc2 (funext fun r => ?_)
    simp only [loopState]
    by_cases hr0 : r = 0
    · rw [hr0, if_pos rfl, hFr2 0 (by omega) (by omega), hm]
    · rw [if_neg hr0]
      by_cases hr1 : r = 1
      · rw [hr1, if_pos rfl, hk2, hk]
      · rw [if_neg hr1]
        by_cases hr2 : r = 2
        · rw [hr2, harg2]
        · rw [hFr2 r hr2 hr1]
          by_cases hr3 : r = 3
          · rw [hr3, hres, hzero]
          · by_cases hr4 : r = 4
            · rw [hr4, hout]
            · by_cases hr5 : r = 5
              · rw [hr5, hblk]
              · -- Above the scratch, the loop state is zero and nothing wrote there.
                by_cases hrhi : r < hi
                · exact hz r (by omega) hrhi
                · rw [hFrHi r (by omega) (by omega)]
                  simp only [loopState]
                  rw [if_neg hr0, if_neg hr1]
  rw [← hs2]
  exact reaches_trans hr1 hr2

/-- A bound that works: the test's decrement decodes the answer, the drain
    moves it to the output, and the finish leaves it alone in register
    zero. -/
theorem probe_stop (F : Nat → Nat) (ev : Program) (hi : Nat) (hhi : 14 ≤ hi)
    (hev : ∀ (p : Program), EmbeddedAt p 51 ev →
      Computes p 51 (51 + ev.length) 2 3 6 hi F)
    (m j x : Nat) (hsucc : F (Nat.pair j m) = x + 1) :
    ∃ t, RunsTo (searchProg ev) (loopState m j) t ∧ t.regs = resultRegs x := by
  rcases probe_eval F ev hi hhi hev m j with
    ⟨s1, hr1, hpc1, hres, _, _, hout, hblk, hz, hFrHi⟩
  rcases searchTail_stop (searchProg ev) 4 1 2 3 5 0 (51 + ev.length)
    (by omega) (by omega) (by omega)
    (searchProg_embeddedAt_tail ev) s1 x hpc1 (by rw [hres, hsucc]) hout with
    ⟨s2, hr2, hpc2, hval, harg2, hres2, hFr2⟩
  -- Only the argument, the bound and the answer are still non-zero.
  have hclear : ∀ r, r ≠ 0 → r ≠ 1 → r ≠ 4 → s2.regs r = 0 := by
    intro r hr0 hr1 hr4
    by_cases hr2' : r = 2
    · rw [hr2', harg2]
    · by_cases hr3 : r = 3
      · rw [hr3, hres2]
      · rw [hFr2 r hr4 hr2' hr3]
        by_cases hr5 : r = 5
        · rw [hr5, hblk]
        · by_cases hrhi : r < hi
          · exact hz r (by omega) hrhi
          · rw [hFrHi r hr2' (by omega)]
            simp only [loopState]
            rw [if_neg hr0, if_neg hr1]
  rcases finishFrag_effect (searchProg ev) _ (searchProg_embeddedAt_finish ev) s2 hpc2 hclear with
    ⟨t, hrun, hregs⟩
  exact ⟨t, runsTo_of_reaches_runsTo _ _ _ _ (reaches_trans hr1 hr2) hrun, by rw [hregs, hval]⟩

/-- Chaining retries: if every bound below `j` fails, the machine walks from
    the first iteration to the `j`-th. -/
theorem probe_reaches (F : Nat → Nat) (ev : Program) (hi : Nat) (hhi : 14 ≤ hi)
    (hev : ∀ (p : Program), EmbeddedAt p 51 ev →
      Computes p 51 (51 + ev.length) 2 3 6 hi F)
    (m j : Nat) (hfail : ∀ i, i < j → F (Nat.pair i m) = 0) :
    Reaches (searchProg ev) (loopState m 0) (loopState m j) := by
  induction j with
  | zero => exact Reaches.refl _
  | succ i ih =>
      exact reaches_trans (ih fun t ht => hfail t (by omega))
        (probe_retry F ev hi hhi hev m i (hfail i (by omega)))

/-- The forward direction: a code that returns `x` makes the machine halt
    holding `x`. The bound is the least one the evaluator succeeds at, which
    exists because the code halts; below it every pass retries, and at it the
    tail stops. What the evaluator found there is the code's result, a code
    having only one. -/
theorem searchProg_runsTo_of_mem (c : Nat) (ev : Program) (hi : Nat) (hhi : 14 ≤ hi)
    (hev : ∀ (p : Program), EmbeddedAt p 51 ev →
      Computes p 51 (51 + ev.length) 2 3 6 hi (evalnAt c))
    (n x : Nat) (hx : x ∈ Code.eval (Denumerable.ofNat Code c) n) :
    ∃ t, RunsTo (searchProg ev) (loopState n 0) t ∧ t.regs = resultRegs x := by
  have hex : ∃ k, evalnAt c (Nat.pair k n) ≠ 0 :=
    (evalnAt_dom_iff c n).mp (Part.dom_iff_mem.mpr ⟨x, hx⟩)
  set j : Nat := Nat.find hex with hj
  -- Every smaller bound fails, by minimality.
  have hfail : ∀ i, i < j → evalnAt c (Nat.pair i n) = 0 := by
    intro i hi'
    by_contra hc
    have hle : Nat.find hex ≤ i := Nat.find_le hc
    rw [← hj] at hle
    omega
  -- The chosen bound succeeds, so the result is one above the answer.
  obtain ⟨y, hy⟩ : ∃ y, evalnAt c (Nat.pair j n) = y + 1 := by
    rcases Nat.eq_zero_or_pos (evalnAt c (Nat.pair j n)) with h | h
    · exact absurd h (Nat.find_spec hex)
    · exact ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
  have hyx : y = x :=
    Part.mem_unique (Code.evaln_sound ((evalnAt_eq_succ_iff j c n y).mp hy)) hx
  rcases probe_stop (evalnAt c) ev hi hhi hev n j y hy with ⟨t, hrun, hregs⟩
  exact ⟨t, runsTo_of_reaches_runsTo _ _ _ _
    (probe_reaches (evalnAt c) ev hi hhi hev n j hfail) hrun, by rw [hregs, hyx]⟩

/-- A code that halts on its input makes the machine halt. -/
theorem searchProg_halts_of_dom (c : Nat) (ev : Program) (hi : Nat) (hhi : 14 ≤ hi)
    (hev : ∀ (p : Program), EmbeddedAt p 51 ev →
      Computes p 51 (51 + ev.length) 2 3 6 hi (evalnAt c))
    (n : Nat) (hdom : (Code.eval (Denumerable.ofNat Code c) n).Dom) :
    ∃ t, RunsTo (searchProg ev) (loopState n 0) t := by
  rcases Part.dom_iff_mem.mp hdom with ⟨x, hx⟩
  rcases searchProg_runsTo_of_mem c ev hi hhi hev n x hx with ⟨t, hrun, _⟩
  exact ⟨t, hrun⟩

/-- Consecutive iterations differ, the bound having gone up. This is what
    stops the divergence argument from being satisfied by a machine that
    stands still: each pass has to cost at least one step. -/
theorem loopState_ne_succ (m j : Nat) : loopState m j ≠ loopState m (j + 1) := by
  intro heq
  have h := congrArg (fun s => s.regs 1) heq
  simp only [loopState, if_neg (by omega : (1 : Nat) ≠ 0), if_pos trivial] at h
  omega

/-- The backward direction: the machine halting makes the code halt.

    Nothing here inspects where the machine stopped. If the code diverges,
    no bound ever succeeds, so `probe_retry` applies at every pass and the
    iterations go on forever. The step relation is a function, so that single
    infinite path is the machine's whole future: there is no other branch it
    could have taken to a halt, and `no_runsTo_of_diverges` turns the path
    into the contradiction directly. -/
theorem searchProg_dom_of_halts (c : Nat) (ev : Program) (hi : Nat) (hhi : 14 ≤ hi)
    (hev : ∀ (p : Program), EmbeddedAt p 51 ev →
      Computes p 51 (51 + ev.length) 2 3 6 hi (evalnAt c))
    (n : Nat) (hrun : ∃ u, RunsTo (searchProg ev) (loopState n 0) u) :
    (Code.eval (Denumerable.ofNat Code c) n).Dom := by
  rcases hrun with ⟨u, hu⟩
  by_contra hnd
  -- No bound succeeds, so every pass retries.
  have hfail : ∀ j, evalnAt c (Nat.pair j n) = 0 := by
    intro j
    by_contra hc
    exact hnd ((evalnAt_dom_iff c n).mpr ⟨j, hc⟩)
  exact no_runsTo_of_diverges (searchProg ev) (loopState n)
    (fun j => probe_retry (evalnAt c) ev hi hhi hev _ j (hfail j))
    (fun j => loopState_ne_succ _ j) u hu

/-- The bounded evaluator's fragment for a fixed code, placed where the
    machine wants it: at address fifty-one, reading `arg` into `res`, over a
    scratch region starting at six and wide enough for the head's working
    block.

    `RegComputable` cannot be used here, since it existentially binds its own
    base and registers, and there is no reason they would be these.
    `primrec_builds` is the right entry point, being parametric in exactly
    those choices, and `computes_mono_hi` then widens the region to cover the
    head's block. -/
theorem exists_evalFrag (F : Nat → Nat) (hF : Nat.Primrec F) :
    ∃ (ev : Program) (hi : Nat), 14 ≤ hi ∧
      ∀ (p : Program), EmbeddedAt p 51 ev → Computes p 51 (51 + ev.length) 2 3 6 hi F := by
  rcases primrec_builds hF 2 3 6 (by omega) (by omega) (by omega) 51 with
    ⟨hi, frag, hlo, hc⟩
  refine ⟨frag, max hi 14, by omega, fun p hemb => ?_⟩
  exact computes_mono_hi p 51 _ 2 3 6 hi (max hi 14) F
    (by omega) (by omega) (hc p hemb)

/-- A register machine for every `Nat.Partrec` function: started on `n` it
    halts exactly when `f n` is defined, and then holds the value in register
    zero with every other register clear. -/
theorem machine_computes {f : Nat →. Nat} (hf : Nat.Partrec f) :
    ∃ (U : Program), ∀ (n : Nat),
      ((∃ t, RunsTo U (loopState n 0) t) ↔ (f n).Dom) ∧
      ∀ x ∈ f n, ∃ t, RunsTo U (loopState n 0) t ∧ t.regs = resultRegs x := by
  rcases Code.exists_code.mp hf with ⟨code, rfl⟩
  rcases exists_evalFrag _ (evalnAt_primrec (Encodable.encode code)) with ⟨ev, hi, hhi, hev⟩
  refine ⟨searchProg ev, fun n => ?_⟩
  have hdom := searchProg_dom_of_halts (Encodable.encode code) ev hi hhi hev n
  have hhalts := searchProg_halts_of_dom (Encodable.encode code) ev hi hhi hev n
  have hmem := searchProg_runsTo_of_mem (Encodable.encode code) ev hi hhi hev n
  rw [Denumerable.ofNat_encode] at hdom hhalts hmem
  exact ⟨⟨hdom, hhalts⟩, hmem⟩

/-- Running a code on an argument, both packed into one number, is itself
    `Nat.Partrec`. This is what makes a universal machine a special case
    of `machine_computes`. -/
theorem partrec_evalPacked : Nat.Partrec (fun m =>
    Code.eval (Denumerable.ofNat Code m.unpair.1) m.unpair.2) := by
  rw [← Partrec.nat_iff]
  exact Code.eval_part.comp
    ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp Computable.unpair)

/-- A single register machine whose halting decides every code's halting: the
    machine for `partrec_evalPacked`.

    The program is fixed once and for all; only the initial state varies,
    and it varies in one register, holding the code number paired with the
    input. Halting from that state is equivalent to the code halting on the
    input, so any decision procedure for the machine's halting would decide
    `Nat.Partrec.Code`'s. -/
theorem universal_machine : ∃ (U : Program), ∀ (c n : Nat),
    (∃ t, RunsTo U (loopState (Nat.pair c n) 0) t) ↔
      (Code.eval (Denumerable.ofNat Code c) n).Dom := by
  rcases machine_computes partrec_evalPacked with ⟨U, hU⟩
  refine ⟨U, fun c n => ?_⟩
  have h := (hU (Nat.pair c n)).1
  simpa only [Nat.unpair_pair] using h

end Register

end LeanBF
