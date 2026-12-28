/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.UnaryCompiler

/-!
# Decimal Input and Output for Small Cells

`Core.UnaryCompiler` compiles a two-counter machine for cells as small as a
bit, but reads and writes numbers in unary. Given cells that can hold a
character, this wraps the same machine in a program that reads and writes
ordinary decimal numbers.

The wrapping does as little as it can. The machine works on `2 ^ s`, and
outside it the program only doubles that number or counts it modulo `13`.
Everything else, such as multiplying by ten or finding the next digit to
write, is asked of the machine itself, which is called once per digit. So it
has to be a machine for `Theory.DigitMachine`'s `stepFun f` and not for `f`.

Between calls the control cells of the machine are all zero, and four of them
are borrowed: cell `2` says whether to go round again, and cells `3`, `4` and
`5` count.

## Main definitions

* `Unary.incsAt`: Add a constant to a cell.
* `Unary.decsAt`: Subtract a constant from a cell.
* `Unary.double`: Double the right-hand counter.
* `Unary.addExponent`: Double it as many times as cell `3` says.
* `Unary.readNumber`: Read a number.
* `Unary.countRound`: Count down from `13`, over and over.
* `Unary.remainder`: The right-hand counter modulo `13`.
* `Unary.writeChar`: Write a digit.
* `Unary.writeNumber`: Write a number.
* `Unary.decimalProgram`: The whole program.
-/

namespace LeanBF

namespace Unary

/-- Add `k` to cell `q`. -/
def incsAt (q : Int) (k : Nat) : Program := atCell q (List.replicate k .inc_val)

/-- Subtract `k` from cell `q`. -/
def decsAt (q : Int) (k : Nat) : Program := atCell q (List.replicate k .dec_val)

/-- Double the right-hand counter, by way of the left-hand one. -/
def double (b : Int) : Program :=
  whileCell (b + 1) (decRight b ++ (incLeft ++ incLeft)) ++ moveBack b

/-- Count cell `3` down to zero, doubling each time. -/
def addExponent (b : Int) : Program := whileCell 3 (decsAt 3 1 ++ double b)

/-- Read a number, calling the machine `c` before each character. A newline
    or the end of the input ends it. -/
def readNumber (b : Int) (c : Program) : Program :=
  incRight b ++ (incsAt 2 1 ++ whileCell 2 (decsAt 2 1 ++ (c ++ (atCell 3 [.read] ++
    whileCell 3 (decsAt 3 10 ++
      whileCell 3 (decsAt 3 38 ++ (addExponent b ++ incsAt 2 1)))))))

/-- Subtract one from cell `3`, and if that makes it zero set it to `13`.
    Cells `4` and `5` start and end at zero. -/
def countRound : Program :=
  decsAt 3 1 ++ (incsAt 5 1 ++
    (whileCell 3 (decsAt 5 1 ++ whileCell 3 (decsAt 3 1 ++ incsAt 4 1)) ++
      (whileCell 5 (decsAt 5 1 ++ incsAt 3 13) ++ whileCell 4 (decsAt 4 1 ++ incsAt 3 1))))

/-- Set cell `3` to `13` less the right-hand counter modulo `13`. -/
def remainder (b : Int) : Program :=
  incsAt 3 13 ++ (whileCell (b + 1) (decRight b ++ (incLeft ++ countRound)) ++ moveBack b)

/-- Write the character numbered `59` less cell `3`, and clear the cell. -/
def writeChar : Program :=
  incsAt 4 59 ++ (whileCell 3 (decsAt 3 1 ++ decsAt 4 1) ++
    (atCell 4 [.write] ++ whileCell 4 (decsAt 4 1)))

/-- Write a number, calling the machine `c` after each digit. -/
def writeNumber (b : Int) (c : Program) : Program :=
  incsAt 2 1 ++ whileCell 2 (decsAt 2 1 ++ (remainder b ++ (decsAt 3 1 ++
    whileCell 3 (writeChar ++ (c ++ incsAt 2 1)))))

/-- Read a number, apply the machine to it once more to compute the function,
    and write the result. -/
def decimalProgram (m : Minsky.Program) : Program :=
  (readNumber (base m.length) (compile m) ++ (incsAt 3 10 ++ addExponent (base m.length))) ++
    (compile m ++ writeNumber (base m.length) (compile m))

end Unary

end LeanBF
