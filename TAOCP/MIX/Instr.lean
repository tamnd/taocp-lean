/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Machine

/-!
# The instruction format (Section 1.3.1)

An instruction word has the form `± AA I F C`. The sign and the two bytes `AA` give the address, `I` is the index specification, `F` is the modification (usually a field) and `C` is the operation code. The decoded form below keeps the five parts as natural numbers, so that a later assembler can build an instruction without the byte size.
-/

namespace TAOCP.MIX

variable {b : ℕ}

/-- The parts of an instruction word. -/
structure Instr where
  /-- The sign of the address. -/
  sign : Sign
  /-- The magnitude `AA` of the address, taken from two bytes. -/
  aa : ℕ
  /-- The index specification `I`. -/
  i : ℕ
  /-- The modification `F`. -/
  f : ℕ
  /-- The operation code `C`. -/
  c : ℕ
  deriving DecidableEq, Repr

/-- The signed address `± AA`. -/
def Instr.addr (ins : Instr) : ℤ := ins.sign.toInt * ins.aa

/-- The parts of a word that is used as an instruction. -/
def Word.decode (w : Word b) : Instr :=
  ⟨w.sign, w.b1 * b + w.b2, w.b3, w.b4, w.b5⟩

/-- The word of an instruction. A part that is too large for a byte is cut modulo `b`. -/
def Instr.encode [NeZero b] (ins : Instr) : Word b :=
  ⟨ins.sign, byteOf (ins.aa / b), byteOf ins.aa, byteOf ins.i, byteOf ins.f, byteOf ins.c⟩

/-- Encoding then decoding gives the instruction back when its parts fit. -/
theorem Instr.decode_encode [ByteSize b] (ins : Instr) (h1 : ins.aa < b * b) (h2 : ins.i < b)
    (h3 : ins.f < b) (h4 : ins.c < b) : (ins.encode (b := b)).decode = ins := by
  have hq : ins.aa / b < b := Nat.div_lt_of_lt_mul h1
  have hb : 0 < b := ByteSize.pos
  obtain ⟨s, aa, i, f, c⟩ := ins
  simp only [Instr.encode, Word.decode, byteOf_val, Instr.mk.injEq, true_and]
  refine ⟨?_, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4⟩
  rw [Nat.mod_eq_of_lt hq]
  have := Nat.div_add_mod aa b
  linarith

/-- Decoding then encoding gives the word back, for every word. -/
theorem Word.encode_decode [ByteSize b] (w : Word b) : (w.decode).encode = w := by
  obtain ⟨s, b1, b2, b3, b4, b5⟩ := w
  simp only [Word.decode, Instr.encode]
  have hb : 0 < b := ByteSize.pos
  have e1 : (b1.val * b + b2) / b = b1.val := div_horner b2.isLt
  have e2 : (b1.val * b + b2) % b = b2.val := mod_horner b2.isLt
  simp only [e1, Word.mk.injEq, true_and]
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
    simp [Nat.mod_eq_of_lt, e2]

/-- The instruction `OP ADDRESS,I(F)` as a word, from a signed address. -/
def Instr.mk' (addr : ℤ) (i f c : ℕ) : Instr := ⟨Sign.ofInt addr .plus, addr.natAbs, i, f, c⟩

example : (Instr.mk' 2000 0 5 8).encode (b := 64) = ⟨.plus, 31, 16, 0, 5, 8⟩ := by decide
example : (Instr.mk' (-2000) 4 5 8).encode (b := 100) = ⟨.minus, 20, 0, 4, 5, 8⟩ := by decide

end TAOCP.MIX
