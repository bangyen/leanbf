/-
Copyright (c) 2026 Bangyen Pham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bangyen Pham
-/
import LeanBF.Core.Instruction
import Mathlib.Computability.Primrec.List

/-!
# Programs as Numbers

Every program is numbered, and every number is a program. A list is `0` when
empty and otherwise one more than its head paired with its tail, which is how
Mathlib numbers lists. The six commands that hold nothing are `0` to `5`, and
a loop is `6` more than the number of its body.

Instructions and programs contain each other, so an encoding would normally
bring recursion through the nesting into every later proof. Here it does not:
taking a loop's body out is subtracting `6`, and putting it back is adding
`6`. The nesting is dealt with once, in showing that the numbering is a
bijection.

## Main definitions

* `encodeInstr`: The number of an instruction.
* `encodeProg`: The number of a program.
* `decodeInstr`: The instruction with a given number.
* `decodeProg`: The program with a given number.
* `instrEquivNat`: The numbering of instructions as a bijection.
* `loopBody`: The body of a loop, and the empty program otherwise.

## Theorems

* `decodeInstr_encodeInstr`: Decoding undoes encoding, for an instruction.
* `decodeProg_encodeProg`: Decoding undoes encoding, for a program.
* `encode_decode`: Encoding undoes decoding, for both.
* `encode_instr`: Mathlib's numbering of instructions is this one.
* `encode_prog`: Mathlib's numbering of programs is this one.
* `loopBody_primrec`: Taking a loop's body out is primitive recursive.
* `loop_primrec`: Making a loop is primitive recursive.
-/

namespace LeanBF

mutual
  /-- The number of an instruction, mutual with `encodeProg`. -/
  def encodeInstr : Instruction → Nat
    | .inc_ptr => 0
    | .dec_ptr => 1
    | .inc_val => 2
    | .dec_val => 3
    | .read => 4
    | .write => 5
    | .loop body => encodeProg body + 6
  /-- The number of a program, mutual with `encodeInstr`. -/
  def encodeProg : List Instruction → Nat
    | [] => 0
    | i :: rest => Nat.succ (Nat.pair (encodeInstr i) (encodeProg rest))
end

mutual
  /-- The instruction with a given number, mutual with `decodeProg`. -/
  def decodeInstr : Nat → Instruction
    | 0 => .inc_ptr
    | 1 => .dec_ptr
    | 2 => .inc_val
    | 3 => .dec_val
    | 4 => .read
    | 5 => .write
    | n + 6 => .loop (decodeProg n)
  termination_by n => n
  decreasing_by omega
  /-- The program with a given number, mutual with `decodeInstr`. -/
  def decodeProg : Nat → List Instruction
    | 0 => []
    | n + 1 => decodeInstr n.unpair.1 :: decodeProg n.unpair.2
  termination_by n => n
  decreasing_by
    · exact Nat.lt_succ_of_le (Nat.unpair_left_le n)
    · exact Nat.lt_succ_of_le (Nat.unpair_right_le n)
end

mutual

/-- Decoding undoes encoding, for an instruction. -/
theorem decodeInstr_encodeInstr : ∀ i : Instruction, decodeInstr (encodeInstr i) = i
  | .inc_ptr | .dec_ptr | .inc_val | .dec_val | .read | .write => by
      rw [encodeInstr, decodeInstr]
  | .loop body => by
      rw [encodeInstr, decodeInstr, decodeProg_encodeProg body]

/-- Decoding undoes encoding, for a program. -/
theorem decodeProg_encodeProg : ∀ p : List Instruction, decodeProg (encodeProg p) = p
  | [] => by rw [encodeProg, decodeProg]
  | i :: rest => by
      rw [encodeProg, decodeProg, Nat.unpair_pair, decodeInstr_encodeInstr i,
        decodeProg_encodeProg rest]
end

/-- Encoding undoes decoding, for instructions and programs together. -/
theorem encode_decode (n : Nat) :
    encodeInstr (decodeInstr n) = n ∧ encodeProg (decodeProg n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      constructor
      · match n with
        | 0 | 1 | 2 | 3 | 4 | 5 => rw [decodeInstr, encodeInstr]
        | n + 6 => rw [decodeInstr, encodeInstr, (ih n (by omega)).2]
      · match n with
        | 0 => rw [decodeProg, encodeProg]
        | n + 1 =>
            rw [decodeProg, encodeProg,
              (ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le n))).1,
              (ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le n))).2, Nat.pair_unpair]

/-- The numbering of instructions, as a bijection. -/
def instrEquivNat : Instruction ≃ Nat where
  toFun := encodeInstr
  invFun := decodeInstr
  left_inv := decodeInstr_encodeInstr
  right_inv := fun n => (encode_decode n).1

instance : Denumerable Instruction := Denumerable.mk' instrEquivNat

/-- Mathlib's numbering of instructions is this one, by definition. -/
theorem encode_instr (i : Instruction) : Encodable.encode i = encodeInstr i := rfl

/-- Mathlib's numbering of programs, as lists of instructions, is this one. -/
theorem encode_prog : ∀ p : Program, Encodable.encode p = encodeProg p
  | [] => by rw [encodeProg, Encodable.encode_list_nil]
  | i :: rest => by
      rw [encodeProg, Encodable.encode_list_cons, encode_prog rest, encode_instr]

/-- The body of a loop, and the empty program for any other instruction. -/
def loopBody : Instruction → Program
  | .loop body => body
  | _ => []

/-- Taking a loop's body out is subtracting `6`. -/
theorem loopBody_primrec : Primrec loopBody := by
  apply Primrec.encode_iff.mp
  refine (Primrec.nat_sub.comp Primrec.encode (Primrec.const 6)).of_eq fun i => ?_
  rw [encode_prog, encode_instr]
  cases i <;> rw [encodeInstr, loopBody]
  case loop body => exact Nat.add_sub_cancel _ _
  all_goals first | rw [encodeProg] | (intro b h; cases h)

/-- Making a loop is adding `6`. -/
theorem loop_primrec : Primrec Instruction.loop := by
  apply Primrec.encode_iff.mp
  refine (Primrec.nat_add.comp Primrec.encode (Primrec.const 6)).of_eq fun body => ?_
  rw [encode_prog, encode_instr, encodeInstr]

end LeanBF
