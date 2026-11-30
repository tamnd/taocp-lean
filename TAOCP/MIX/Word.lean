/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# MIX words (Section 1.3.1)

A MIX byte holds `b` values, where `b` is any number from 64 to 100. A word is a sign and five bytes. An index register is a sign and two bytes. Every definition below takes the byte size `b` as a parameter. The class `ByteSize b` records `64 ≤ b ∧ b ≤ 100`. It is a hypothesis only where a definition or a lemma needs a nonzero `b`.

The magnitude of a word is the number written by its five bytes in base `b`. The value of a word is the magnitude with the sign. Plus zero and minus zero are different words with the same value.
-/

namespace TAOCP.MIX

/-- The byte size `b` of a MIX machine is at least 64 and at most 100. -/
class ByteSize (b : ℕ) : Prop where
  /-- A byte holds at least 64 values. -/
  ge : 64 ≤ b
  /-- A byte holds at most 100 values. -/
  le : b ≤ 100

theorem ByteSize.pos {b : ℕ} [h : ByteSize b] : 0 < b := by
  have := h.ge
  omega

instance (b : ℕ) [ByteSize b] : NeZero b := ⟨by have := ByteSize.pos (b := b); omega⟩

instance : ByteSize 64 := ⟨by decide, by decide⟩

instance : ByteSize 100 := ⟨by decide, by decide⟩

/-- A byte of a MIX machine with byte size `b`: a number less than `b`. -/
abbrev Byte (b : ℕ) : Type := Fin b

/-- The sign of a MIX word or register. -/
inductive Sign where
  /-- The sign `+`. -/
  | plus
  /-- The sign `-`. -/
  | minus
  deriving DecidableEq, Repr

/-- The opposite sign. -/
def Sign.neg : Sign → Sign
  | .plus => .minus
  | .minus => .plus

/-- The sign as the integer `1` or `-1`. -/
def Sign.toInt : Sign → ℤ
  | .plus => 1
  | .minus => -1

/-- The sign of an integer. Zero gets the sign `old`, so that the sign of a zero result is kept. -/
def Sign.ofInt (r : ℤ) (old : Sign) : Sign :=
  if r < 0 then .minus else if 0 < r then .plus else old

/-- A MIX word: a sign and five bytes. The bytes are numbered 1 to 5 from the left. -/
structure Word (b : ℕ) where
  /-- The sign, called position 0 in field specifications. -/
  sign : Sign
  /-- Byte 1, the most significant. -/
  b1 : Byte b
  /-- Byte 2. -/
  b2 : Byte b
  /-- Byte 3. -/
  b3 : Byte b
  /-- Byte 4. -/
  b4 : Byte b
  /-- Byte 5, the least significant. -/
  b5 : Byte b
  deriving DecidableEq, Repr

/-- The contents of an index register or of rJ: a sign and two bytes. -/
structure Half (b : ℕ) where
  /-- The sign. For rJ it is always plus. -/
  sign : Sign
  /-- The more significant byte, byte 4 of a word. -/
  hi : Byte b
  /-- The less significant byte, byte 5 of a word. -/
  lo : Byte b
  deriving DecidableEq, Repr

variable {b : ℕ}

/-- The byte that holds `n` modulo `b`. -/
def byteOf [NeZero b] (n : ℕ) : Byte b := ⟨n % b, Nat.mod_lt _ (Nat.pos_of_neZero b)⟩

@[simp] theorem byteOf_val [NeZero b] (n : ℕ) : (byteOf (b := b) n).val = n % b := rfl

/-- Five digits in base `b`, most significant first. -/
def horner5 (b d1 d2 d3 d4 d5 : ℕ) : ℕ := (((d1 * b + d2) * b + d3) * b + d4) * b + d5

/-- The magnitude of a word: its five bytes read in base `b`. -/
def Word.mag (w : Word b) : ℕ := horner5 b w.b1 w.b2 w.b3 w.b4 w.b5

/-- The value of a word: its magnitude with its sign. -/
def Word.value (w : Word b) : ℤ := w.sign.toInt * w.mag

/-- The magnitude of a two byte register. -/
def Half.mag (h : Half b) : ℕ := h.hi * b + h.lo

/-- The value of a two byte register. -/
def Half.value (h : Half b) : ℤ := h.sign.toInt * h.mag

/-- The word with sign `s` whose magnitude is `n` modulo `b ^ 5`. -/
def Word.ofMag [NeZero b] (s : Sign) (n : ℕ) : Word b :=
  ⟨s, byteOf (n / b / b / b / b), byteOf (n / b / b / b), byteOf (n / b / b), byteOf (n / b),
    byteOf n⟩

/-- The two byte register with sign `s` whose magnitude is `n` modulo `b ^ 2`. -/
def Half.ofMag [NeZero b] (s : Sign) (n : ℕ) : Half b := ⟨s, byteOf (n / b), byteOf n⟩

/-- The word of an integer. A zero gets the sign `old`. A magnitude of `b ^ 5` or more is cut
modulo `b ^ 5`, which is what an overflow leaves in a register. -/
def Word.ofInt [NeZero b] (r : ℤ) (old : Sign) : Word b := Word.ofMag (Sign.ofInt r old) r.natAbs

/-- The two byte register of an integer, with the same convention for zero and for large numbers. -/
def Half.ofInt [NeZero b] (r : ℤ) (old : Sign) : Half b := Half.ofMag (Sign.ofInt r old) r.natAbs

/-- The word with sign plus and all bytes zero. -/
def Word.zero [NeZero b] : Word b := Word.ofMag .plus 0

/-- The register with sign plus and both bytes zero. -/
def Half.zero [NeZero b] : Half b := Half.ofMag .plus 0

/-- A two byte register seen as a word. Bytes 1 to 3 are zero. -/
def Half.toWord [NeZero b] (h : Half b) : Word b :=
  ⟨h.sign, byteOf 0, byteOf 0, byteOf 0, h.hi, h.lo⟩

/-- The sign and the last two bytes of a word. -/
def Word.toHalf (w : Word b) : Half b := ⟨w.sign, w.b4, w.b5⟩

/-- True when bytes 1 to 3 of the word are zero, so that it fits an index register. -/
def Word.fitsHalf (w : Word b) : Bool := w.b1.val == 0 && w.b2.val == 0 && w.b3.val == 0

/-- The word with the opposite sign. -/
def Word.negate (w : Word b) : Word b := { w with sign := w.sign.neg }

theorem horner_lt {x y k : ℕ} (hx : x < b ^ k) (hy : y < b) : x * b + y < b ^ (k + 1) := by
  calc x * b + y < x * b + b := by omega
    _ = (x + 1) * b := by ring
    _ ≤ b ^ k * b := Nat.mul_le_mul_right _ hx
    _ = b ^ (k + 1) := by ring

/-- The magnitude of a word is less than `b ^ 5`. -/
theorem Word.mag_lt (w : Word b) : w.mag < b ^ 5 := by
  have h1 : w.b1.val < b ^ 1 := by simp
  have h2 := horner_lt h1 w.b2.isLt
  have h3 := horner_lt h2 w.b3.isLt
  have h4 := horner_lt h3 w.b4.isLt
  exact horner_lt h4 w.b5.isLt

/-- The magnitude of a two byte register is less than `b ^ 2`. -/
theorem Half.mag_lt (h : Half b) : h.mag < b ^ 2 := by
  have h1 : h.hi.val < b ^ 1 := by simp
  exact horner_lt h1 h.lo.isLt

theorem Sign.natAbs_toInt_mul (s : Sign) (n : ℕ) : ((s.toInt * n : ℤ)).natAbs = n := by
  cases s <;> simp [Sign.toInt]

/-- The value of a word has absolute value less than `b ^ 5`. -/
theorem Word.natAbs_value_lt (w : Word b) : w.value.natAbs < b ^ 5 := by
  rw [Word.value, Sign.natAbs_toInt_mul]
  exact w.mag_lt

/-- The value of a word, as an integer, is strictly between `-b ^ 5` and `b ^ 5`. -/
theorem Word.abs_value_lt (w : Word b) : |w.value| < (b : ℤ) ^ 5 := by
  have h := w.natAbs_value_lt
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

/-- The value of a two byte register has absolute value less than `b ^ 2`. -/
theorem Half.natAbs_value_lt (h : Half b) : h.value.natAbs < b ^ 2 := by
  rw [Half.value, Sign.natAbs_toInt_mul]
  exact h.mag_lt

theorem digits_sum (n q1 q2 q3 q4 q5 r0 r1 r2 r3 r4 : ℕ) (e0 : b * q1 + r0 = n)
    (e1 : b * q2 + r1 = q1) (e2 : b * q3 + r2 = q2) (e3 : b * q4 + r3 = q3)
    (e4 : b * q5 + r4 = q4) : horner5 b r4 r3 r2 r1 r0 + b ^ 5 * q5 = n := by
  have h0 : (b : ℤ) * q1 + r0 = n := by exact_mod_cast e0
  have h1 : (b : ℤ) * q2 + r1 = q1 := by exact_mod_cast e1
  have h2 : (b : ℤ) * q3 + r2 = q2 := by exact_mod_cast e2
  have h3 : (b : ℤ) * q4 + r3 = q3 := by exact_mod_cast e3
  have h4 : (b : ℤ) * q5 + r4 = q4 := by exact_mod_cast e4
  have : ((horner5 b r4 r3 r2 r1 r0 + b ^ 5 * q5 : ℕ) : ℤ) = n := by
    simp only [horner5]
    push_cast
    linear_combination h0 + (b : ℤ) * h1 + (b : ℤ) ^ 2 * h2 + (b : ℤ) ^ 3 * h3 + (b : ℤ) ^ 4 * h4
  exact_mod_cast this

/-- Cutting a number into five bytes and reading them back gives the number modulo `b ^ 5`. -/
theorem Word.mag_ofMag [NeZero b] (s : Sign) (n : ℕ) : (Word.ofMag (b := b) s n).mag = n % b ^ 5 := by
  have key := digits_sum (b := b) n (n / b) (n / b / b) (n / b / b / b) (n / b / b / b / b)
    (n / b / b / b / b / b) (n % b) (n / b % b) (n / b / b % b) (n / b / b / b % b)
    (n / b / b / b / b % b) (Nat.div_add_mod _ _) (Nat.div_add_mod _ _) (Nat.div_add_mod _ _)
    (Nat.div_add_mod _ _) (Nat.div_add_mod _ _)
  have hq : n / b / b / b / b / b = n / b ^ 5 := by
    simp only [Nat.div_div_eq_div_mul]
    congr 1
    ring
  rw [hq] at key
  have e := Nat.div_add_mod n (b ^ 5)
  have : (Word.ofMag (b := b) s n).mag = horner5 b (n / b / b / b / b % b) (n / b / b / b % b)
      (n / b / b % b) (n / b % b) (n % b) := rfl
  rw [this]
  linarith

/-- The sign of `Word.ofMag` is the given sign. -/
@[simp] theorem Word.sign_ofMag [NeZero b] (s : Sign) (n : ℕ) :
    (Word.ofMag (b := b) s n).sign = s := rfl

theorem div_horner {x y : ℕ} (hy : y < b) : (x * b + y) / b = x := by
  apply Nat.div_eq_of_lt_le
  · omega
  · have : (x + 1) * b = x * b + b := by ring
    omega

theorem mod_horner {x y : ℕ} (hy : y < b) : (x * b + y) % b = y := by
  have h := Nat.div_add_mod (x * b + y) b
  rw [div_horner hy, Nat.mul_comm b x] at h
  omega

/-- A word is determined by its sign and its magnitude. -/
theorem Word.ofMag_mag [NeZero b] (w : Word b) : Word.ofMag w.sign w.mag = w := by
  obtain ⟨s, b1, b2, b3, b4, b5⟩ := w
  have d1 : horner5 b b1 b2 b3 b4 b5 / b = ((b1.val * b + b2) * b + b3) * b + b4 :=
    div_horner b5.isLt
  have d2 : (((b1.val * b + b2) * b + b3) * b + b4) / b = (b1.val * b + b2) * b + b3 :=
    div_horner b4.isLt
  have d3 : ((b1.val * b + b2) * b + b3) / b = b1.val * b + b2 := div_horner b3.isLt
  have d4 : (b1.val * b + b2) / b = b1.val := div_horner b2.isLt
  have m5 : horner5 b b1 b2 b3 b4 b5 % b = b5.val := mod_horner b5.isLt
  have m4 : (((b1.val * b + b2) * b + b3) * b + b4) % b = b4.val := mod_horner b4.isLt
  have m3 : ((b1.val * b + b2) * b + b3) % b = b3.val := mod_horner b3.isLt
  have m2 : (b1.val * b + b2) % b = b2.val := mod_horner b2.isLt
  have m1 : b1.val % b = b1.val := Nat.mod_eq_of_lt b1.isLt
  simp only [Word.ofMag, Word.mag, d1, d2, d3, d4, Word.mk.injEq, true_and]
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · rw [byteOf_val]; exact m1
  · rw [byteOf_val]; exact m2
  · rw [byteOf_val]; exact m3
  · rw [byteOf_val]; exact m4
  · rw [byteOf_val]; exact m5

/-- Reading the magnitude after `Word.ofMag` with a magnitude below `b ^ 5` loses nothing. -/
theorem Word.mag_ofMag_of_lt [NeZero b] (s : Sign) {n : ℕ} (h : n < b ^ 5) :
    (Word.ofMag (b := b) s n).mag = n := by
  rw [Word.mag_ofMag, Nat.mod_eq_of_lt h]

/-- The value of the word of an integer is the integer, when it is small enough. -/
theorem Word.value_ofInt [NeZero b] (r : ℤ) (old : Sign) (h : r.natAbs < b ^ 5) :
    (Word.ofInt (b := b) r old).value = r := by
  unfold Word.ofInt Word.value
  rw [Word.mag_ofMag_of_lt _ h, Word.sign_ofMag]
  unfold Sign.ofInt
  split_ifs with h1 h2
  · simp only [Sign.toInt]; omega
  · simp only [Sign.toInt]; omega
  · have : r = 0 := by omega
    subst this
    simp

end TAOCP.MIX
