# LeanBF

**Brainfuck computes exactly the computable functions, and no algorithm can
decide whether its programs halt. Both are proved here in Lean 4, about a
machine you can run.**

[![CI](https://github.com/bangyen/leanbf/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/bangyen/leanbf/actions/workflows/lean_action_ci.yml)
[![Lean 4 Version](https://img.shields.io/badge/Lean-4.28.0-blue.svg)](https://leanprover.github.io/)
[![Mathlib4](https://img.shields.io/badge/Mathlib-4-brightgreen.svg)](https://github.com/leanprover-community/mathlib4)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-yellow.svg)](LICENSE)

[Brainfuck](https://en.wikipedia.org/wiki/Brainfuck) is a programming language
with eight one-character commands. LeanBF defines precisely what they do, in
the [Lean 4](https://leanprover.github.io/) theorem prover, and proves what the
language can and cannot do.

## The theorems

**Brainfuck computes exactly the partial recursive functions.** These are the
functions any computer can compute, given enough time and memory.

```lean
theorem partrec_iff_computesFun (f : Nat →. Nat) :
    Nat.Partrec f ↔ ∃ B : Program, ComputesFun B f
```

`ComputesFun B f` says that `B`, started on a blank tape with `n` as its only
input, halts exactly when `f n` is defined, and outputs `[x]` exactly when
`f n` is `x`.

**Halting is undecidable.** No algorithm takes a program and an input and
decides whether the program halts.

```lean
theorem halting_undecidable :
    ¬ ComputablePred fun c : Program × List Nat =>
      halts c.1 { State.mkEmpty with input := c.2 }
```

This is already true of one fixed program with only its input varying
(`brainfuck_input_halting_undecidable`). Halting can be confirmed, though: a
search finds a halting run whenever there is one (`halting_semidecidable`).

**So is every non-trivial question about what a program computes.** This is
Rice's theorem, for Brainfuck. If an algorithm decides from a program `B` whether its
function `progFun B` has some property, then either all partial recursive
functions have it or none do.

```lean
theorem brainfuck_rice (C : Set (Nat →. Nat))
    (h : ComputablePred fun B : Program => progFun B ∈ C) {f g : Nat →. Nat}
    (hf : Nat.Partrec f) (hg : Nat.Partrec g) (hfC : f ∈ C) : g ∈ C
```

In particular, no algorithm tells whether two programs compute the same function
(`equivalence_undecidable`). There is also a program that writes its own code
number (`exists_quine`), by the recursion theorem (`brainfuck_fixed_point`).

**One bit per cell is enough.** The theorems above let a cell hold any number,
but many interpreters give it 8 bits. The same functions can be computed with
8-bit cells, reading and writing ordinary decimal numbers.

```lean
theorem partrec_iff_decimal_byte (f : Nat →. Nat) :
    Nat.Partrec f ↔ ∃ B : Program, ComputesDecimal .byte B f
```

`ComputesDecimal .byte B f` says that `B`, given the text of `n`, halts exactly
when `f n` is defined, and writes the text of `x` exactly when `f n` is `x`. A
one-bit cell cannot hold a character, but it is enough when numbers are read and
written in unary: `n` is given as `n` `1`s.

```lean
theorem partrec_iff_byte (f : Nat →. Nat) :
    Nat.Partrec f ↔ ∃ B : Program, ComputesUnary .byte B f

theorem partrec_iff_bit (f : Nat →. Nat) :
    Nat.Partrec f ↔ ∃ B : Program, ComputesUnary .bit B f
```

In unary, a single program for each function works with every kind of cell
(`unary_computes`), and halting is undecidable for all of them
(`unary_halting_undecidable`).

**On a finite tape, halting is decidable.** Real interpreters have a tape of
fixed length. With 8-bit cells on such a tape, joined at the ends, one algorithm
decides halting for every program, input and tape length.

```lean
theorem ring_halting_decidable_byte :
    ComputablePred fun c : Program × List Nat × Nat =>
      ∃ t, RingRunsTo .byte (c.1, RingState.blank c.2.2 c.2.1) t
```

So for 8-bit Brainfuck it is the unbounded tape that makes halting undecidable.

**With unbounded cells, three of them are enough.** Bound the tape instead of the
cells and nothing is lost: a tape of three cells, or any fixed length above that,
still computes exactly the partial recursive functions. Two cells are
too few: no program for two cells can even square a number.

```lean
theorem partrec_iff_ring {size : Nat} (hsize : 3 ≤ size) (f : Nat →. Nat) :
    Nat.Partrec f ↔ ∃ B : Program, RingComputesFun size B f

theorem ring_universal_iff {size : Nat} (hsize : 1 ≤ size) :
    (∀ f, Nat.Partrec f → ∃ B : Program, RingComputesFun size B f) ↔ 3 ≤ size
```

Halting changes at the same point. With two cells or fewer, one algorithm decides
for every program and input whether the program halts. With three there is none,
though nothing bounds the cells in either case:

```lean
theorem ring_halting_decidable_iff {size : Nat} (hsize : 1 ≤ size) :
    (ComputablePred fun c : Program × List Nat =>
      ∃ t, RingRunsTo .unbounded (c.1, blank size c.2) t) ↔ size ≤ 2
```

The two tapes differ only for a program that goes all the way round: one that
stays within `size` consecutive cells does exactly the same on a tape of `size`
cells (`ring_agrees`), and every halting run fits on a long enough one
(`ring_of_runsToWith`).

**Brainfuck is as fast as a Turing machine, up to a constant factor.** For every
Turing machine there is a program that reads the input, runs the machine and
writes what is left on the tape. If the machine takes `n` steps, the program takes
at most `K * (n + input length + output length + 1)`, where `K` depends only on
the machine. One bit per cell is enough here too.

```lean
theorem turing_computes_bits (M : TM0.Machine (Fin (m + 1)) (Fin (k + 1))) :
    ∃ (P : Program) (K : Nat), ∀ cells : Cells, cells.ExactTo 1 →
      ∀ l : List (Fin (m + 1)), (∀ a ∈ l, a ≠ 0) →
        (∀ n d out rest, HaltsIn M n (TM0.init l) d → (∀ a ∈ out, a ≠ 0) →
          d.Tape.right₀ = .mk (out ++ 0 :: rest) →
          ∃ N ≤ K * (n + l.length + out.length + 1), ∃ t,
            RunsIn cells N (P, { State.mkEmpty with input := toBits (l.map Fin.val) }) t ∧
              t.output.reverse = toBits (out.map Fin.val)) ∧
        ∀ N t, RunsIn cells N (P, { State.mkEmpty with input := toBits (l.map Fin.val) }) t →
          ∃ n ≤ N, ∃ d, HaltsIn M n (TM0.init l) d
```

So every partial recursive function has a program as fast as a Turing machine that
computes it, with numbers written in binary (`brainfuck_computes_binary`). The way
of writing them is the same for all functions.

The other way costs nothing. A program with 8-bit cells that starts with its data on
the tape is a Turing machine with 256 symbols, and the two halt after the same
number of steps (`program_is_machine`).

**Small cells cost only a constant factor.** Any program for cells that hold up to
`B` can be translated to one-bit cells, and each step becomes at most
`10 * B + 20` steps (`widen_simulates`).

The proofs contain no `sorry`, and CI checks that every declaration depends
only on Lean's three standard axioms.

## Run a program

With [elan](https://github.com/leanprover/elan) installed:

```bash
git clone --recurse-submodules https://github.com/bangyen/leanbf.git
cd leanbf
```

Then run any Brainfuck source file, here one that copies its input:

```bash
echo ',[.,]' > cat.bf
echo 'Hello' | lake exe leanbf cat.bf
```

What `leanbf` writes is proved to be the output of the program's halting run
(`runRounds_correct`, or `runRoundsWith_correct` with `--wrap`). That leaves the
reading and writing of bytes, and Lean's compiler, to trust.

It follows the semantics the theorems use, which some programs do not expect:

- **Cells do not wrap** unless you ask. They hold numbers of any size, and `-`
  leaves `0` at `0`. Many programs expect bytes instead, where `255 + 1` is `0`
  and `0 - 1` is `255`: run those with `lake exe leanbf --wrap FILE`. Either way,
  a number written is reduced to a byte.
- **Input is read up front.** A program containing `,` starts once all its
  input has arrived. After the end of the input, `,` reads `0`.
- **Very long files fail.** The parser can overflow the stack on a file much
  longer than 100,000 characters.

## How the proof works

```mermaid
flowchart TB
    F["Partial recursive<br/>function"] --> R["Register<br/>machine"]
    R --> M["Two-counter<br/>Minsky machine"]
    M --> B["Brainfuck<br/>program"]
    B -->|"search for a<br/>halting run"| F
```

**From functions to programs** (`brainfuck_computes`). A partial recursive
function becomes a register machine. Its registers are packed into two
counters, as the exponents of primes, which gives a two-counter Minsky machine.
A compiler turns that into a Brainfuck loop, with a verified loader before it
to read `n` and a verified printer after it to write the answer. Each
translation is proved to halt exactly when its source does.

**From programs to functions** (`partrec_of_outputs`). Only finitely many cells
are ever used, so the tape can be stored as finite data. Programs and tapes are
numbered, and one primitive recursive function then runs any program for a
given number of steps (`runWithin_primrec`). Searching for the number of steps
at which it halts is partial recursive.

**With small cells** (`unary_computes`), a second compiler turns the same
two-counter machine into a program whose cells only ever hold `0` or `1`. Each
counter is a row of `1`s, one on each side of the tape, and the machine's
position is a flag per instruction.

**Undecidability** follows from the first direction: one Brainfuck program can
run every partial recursive function, so deciding whether it halts would solve
the halting problem.

**Rice's theorem** (`exists_computable_compiler`). For this the program has to be
found by an algorithm, from a code for the function. One fixed program runs every
code, so the algorithm only has to put the right code number `c` in front of it,
which it does with `c` copies of a loop that doubles a cell.

**Decimal numbers with small cells** (`decimal_computes`). The compiled machine
works on `2 ^ s`. From outside, the program only doubles that number, which adds
one to `s`, or counts it modulo 13. The machine does the rest: it is called once
per digit read, to multiply by ten, and once per digit written, to put the next
digit where the remainder modulo 13 shows it.

**Three cells** (`ring_computes`). The registers are packed into one number as
powers of primes, and the program counter is packed in with them. The remainder
of that number says which instruction is next and which registers are empty, so
one step is a division and then a multiplication. Doing that with no cell for a
flag is [Ørjan Johansen's method](https://esolangs.org/wiki/Collatz_function):
at every depth, work out the answer as if this were the right remainder, and
undo it if it was not (`Core.PackedCompiler`). Every loop ends where it started,
so how far the pointer goes can be read off the program (`disp`). By the same
argument, a program that computes everything with bytes must have a loop that
moves (`disp_eq_none`).

**Not two** (`two_cell_bound`). A loop ends on a cell that holds zero, so on two
cells it leaves one number. If the body of a loop has a loop in it, then the
state after each round is that number and a constant, and once the number is
large, each round either always shrinks it or always lets it grow (`good_sem`).
A loop that halts must shrink it. So what a program writes is at most a constant
times its input. Put a `.` after every command and the same bound holds for the
cells, all through the run. A run that breaks it never halts, and one that keeps
it halts or repeats. The bound can be computed from the program, so halting is
decidable (`two_cells_halting_decidable`).

**Turing machines** (`turing_simulated`). A square of the machine's tape is a block
of seven cells: the symbol, the state if the head is there, and scratch. One round
of the main loop takes the state and the symbol apart, writes the new ones and
moves by one block. `Uniform` says that a bound on the steps holds for every tape
at once, and it composes, so the bound for a round comes from the bounds for its
parts (`Theory.Steps`). The other compilers are for proving, not running: they
hold `2 ^ n` to work on `n`, and that takes at least `2 ^ n - n` steps, since no
step adds more than one to a cell (`runsIn_le`).

**From large cells to bits** (`widen_simulates`). A cell becomes a block of `B + 2`
cells: a zero, as many ones as the number, and zeros. A command becomes a scan to
the end of the ones and back. The map from the old states to the new ones is exact,
so runs carry over in both directions.

**Decidability on a finite tape** (`ring_halting_decidable`): only finitely many
configurations can be reached, so a run that never halts must repeat one.
Searching for a halting step and for a repetition at the same time always ends.

[ARCHITECTURE.md](ARCHITECTURE.md) goes through each layer in detail.

## What else is proved

- **Turing completeness** (`turingCompleteness_proof`, `compiled_halts_iff`):
  the compiled form of any two-counter machine halts exactly when the machine
  does, holding the same counters.
- **Determinism** (`runsTo_output_deterministic`): a program's output depends
  only on its starting state.
- **Common idioms** (`Theory.Blocks`): what `[-]`, `[->+<]`, `[->+>+<<]`, `[>]`
  and `[<]` do, anywhere inside a larger program and with any kind of cell.
  `Theory.Idioms` also covers scans that never halt.
- **An adder** (`adder_runs`, `adder_runs_byte`): `,>,[-<+>]<.` writes the sum of
  its two inputs, or the sum modulo 256 with 8-bit cells. The proof joins the
  theorems about its parts.
- **A multiplier** (`multiplier_runs`, `multiplier_runs_byte`): the same for the
  product, with one counting loop inside another.
- **A decimal calculator** (`calculator_runs`, `calculator_runs_byte`): reads two
  numbers as text, a line each, and writes their sum as text. Any size of number
  works with unbounded cells, and sums up to 255 with 8-bit cells.
  `bigStep_readDecimal` and `bigStep_printDecimal` are its reader and printer,
  ready to use in other programs.
- **A decimal multiplier** (`decimalMultiplier_runs`,
  `decimalMultiplier_runs_byte`): the same for the product, put together from the
  parts of the calculator and the multiplier.
- **Programs as source** (`parse_sourceOf`): `sourceOf` writes any program as
  Brainfuck source, and parsing that gives the program back.
- **`cat`** (`catRuns`, `cat_halts`): `,[.,]` always halts, and copies its input
  up to the first `0`, whatever the input.
- **Hello World**: the kernel checks that it prints exactly `Hello World!` and
  a newline.

## Related work

That three unbounded cells are enough is not new. In 2011 Ørjan Johansen published
[a translation from iterated Collatz functions](https://esolangs.org/wiki/Collatz_function)
to Brainfuck on three cells, and the proof here uses that method. What it adds is a
program for every partial recursive function that reads `n` and writes `f n`, and a
machine-checked proof. Johansen also
[doubted that two cells would do](https://esolangs.org/wiki/Talk:Brainfuck).
`ring_universal_iff` confirms it; we know of no earlier proof.

The nearest classical results are about two-counter machines. Given a plain `n`, they
[cannot compute `2 ^ n`](https://jjj.de/hakmem/automata.html) (Schroeppel), yet their
halting problem is undecidable. With two Brainfuck cells halting is decidable: such a
machine can jump anywhere, and Brainfuck only has loops.

Brainfuck without `,` and `.` is close to Böhm's language
[P′′](https://en.wikipedia.org/wiki/P%E2%80%B2%E2%80%B2) from 1964, which was already
shown to compute every partial recursive function.

## The language, precisely

Brainfuck's informal specification leaves some details open. LeanBF chooses:

| Detail | Choice |
| :--- | :--- |
| Tape | Unbounded in both directions |
| Cells | Natural numbers of any size; `-` leaves `0` at `0` |
| `,` at the end of the input | Stores `0` |
| Brackets | Paired when the program is parsed, so a loop is a tree |
| Halting | No instructions are left to run |

`Core.Cells` makes the arithmetic of a cell a parameter, which gives versions
of the language with 8-bit and one-bit cells that differ in nothing else.
`leanbf --wrap` runs the 8-bit one.

The programs compiled from recursive functions show that a program exists; they
are not meant to be run. They keep all their data in two numbers built from powers of primes, which are
far too large in practice, and with small cells each number is also written out
in unary.

## Working on the project

| Path | Contents |
| :--- | :--- |
| `LeanBF/Core` | Definitions: the language, the machines, the compiler, the parser |
| `LeanBF/Theory` | The proofs |
| `LeanBF/Examples` | Verified example programs |
| `Tests` | Checks of the definitions on concrete inputs |
| `Main.lean` | The `leanbf` command |

Build everything, then run the checks that CI runs:

```bash
lake exe cache get         # Downloads the pre-compiled Mathlib libraries
lake build
lake test                  # Builds the test suite
lake lint                  # Runs the linter
./scripts/check_all.sh     # Runs the repository guard checks
./scripts/check_axioms.sh  # Checks for non-standard axioms
```

The code follows Mathlib's naming conventions. The guard scripts come from
[lean-guards](https://github.com/bangyen/lean-guards), a submodule at
`scripts/`.

No computable function is without a verified program: `partrec_iff_decimal_byte`
gives one for each, with 8-bit cells and decimal numbers of any size. The examples
are written by hand to be short and readable, not to fill a gap.

Pull requests are welcome. To verify a program of your own, start from
`Examples/Brainfuck/DecimalMultiplier.lean`: it joins finished parts from
`Theory.Blocks`, `Theory.Row` and the decimal reader and printer.

## Citation

If you use this work in your research, please cite:

```bibtex
@misc{pham_leanbf_2026,
  author = {Pham, Bangyen},
  title = {LeanBF: Formal Verification of the Brainfuck Esolang in Lean 4},
  year = {2026},
  url = {https://github.com/bangyen/leanbf}
}
```
