/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Instr

/-!
# Arithmetic on MIX words (Section 1.3.1)

The word level operations behind ADD, MUL, DIV, the shifts, NUM and CHAR. They do not touch the machine state.

Undefined cases. The book says that DIV with a zero divisor or with `|rA| ≥ |V|` fills rA and rX with undefined information. The function `Word.div` returns `none` in that case and the machine leaves rA and rX unchanged and turns the overflow toggle on. Keeping rA and rX is a choice of the model, made so that the state stays a function of the program. A proof must not depend on it.
-/

namespace TAOCP.MIX

variable {b : ℕ} [NeZero b]

/-- Add the integer `v` to a word, as ADD does. The pair is the result and the overflow flag.
On overflow the result keeps the magnitude modulo `b ^ 5` and the sign of the sum. A zero sum
keeps the sign of the word. -/
def Word.addInt (w : Word b) (v : ℤ) : Word b × Bool :=
  (Word.ofInt (w.value + v) w.sign, decide (b ^ 5 ≤ (w.value + v).natAbs))

/-- The sign of a product or quotient of two words: plus if the signs agree. -/
def Sign.mul (s t : Sign) : Sign := if s = t then .plus else .minus

/-- The product of `a` and `v` as the pair of registers (rA, rX), as MUL does. Both signs are
the sign of the product, also when the product is zero. -/
def Word.mul (a v : Word b) : Word b × Word b :=
  let p := a.mag * v.mag
  let s := Sign.mul a.sign v.sign
  (Word.ofMag s (p / b ^ 5), Word.ofMag s (p % b ^ 5))

/-- The ten byte magnitude of the pair of registers (rA, rX). -/
def Word.pair (a x : Word b) : ℕ := a.mag * b ^ 5 + x.mag

/-- The registers (rA, rX) with the signs `sa` and `sx` and the ten byte magnitude `n`. A
magnitude of `b ^ 10` or more is cut modulo `b ^ 10`. -/
def Word.unpair (sa sx : Sign) (n : ℕ) : Word b × Word b :=
  (Word.ofMag sa (n / b ^ 5), Word.ofMag sx n)

/-- DIV: the quotient and the remainder of the pair (a, x) by `v`, as (rA, rX). It is `none` when
`|v| ≤ |a|`, which includes `v = 0`. The quotient has the sign of the quotient of the signs. The
remainder has the sign of `a`. -/
def Word.div (a x v : Word b) : Option (Word b × Word b) :=
  if v.mag ≤ a.mag then none
  else
    let n := Word.pair a x
    some (Word.ofMag (Sign.mul a.sign v.sign) (n / v.mag), Word.ofMag a.sign (n % v.mag))

/-- SLA by `k` bytes. The sign stays. -/
def Word.shiftLeftA (a : Word b) (k : ℕ) : Word b := Word.ofMag a.sign (a.mag * b ^ min k 10)

/-- SRA by `k` bytes. The sign stays. -/
def Word.shiftRightA (a : Word b) (k : ℕ) : Word b := Word.ofMag a.sign (a.mag / b ^ min k 10)

/-- SLAX by `k` bytes. The signs stay. -/
def Word.shiftLeftAX (a x : Word b) (k : ℕ) : Word b × Word b :=
  Word.unpair a.sign x.sign (Word.pair a x * b ^ min k 10)

/-- SRAX by `k` bytes. The signs stay. -/
def Word.shiftRightAX (a x : Word b) (k : ℕ) : Word b × Word b :=
  Word.unpair a.sign x.sign (Word.pair a x / b ^ min k 10)

/-- SLC by `k` bytes: the ten bytes turn left, and the bytes that leave come back on the right.
The subtraction `10 - k % 10` is at most 10. -/
def Word.rotateLeftAX (a x : Word b) (k : ℕ) : Word b × Word b :=
  let n := Word.pair a x
  let r := k % 10
  Word.unpair a.sign x.sign ((n * b ^ r) % b ^ 10 + n / b ^ (10 - r))

/-- SRC by `k` bytes: a turn to the right by `k` is a turn to the left by `10 - k % 10`. -/
def Word.rotateRightAX (a x : Word b) (k : ℕ) : Word b × Word b :=
  Word.rotateLeftAX a x (10 - k % 10)

/-- The number that the ten bytes of (rA, rX) spell as decimal digits. Each byte counts as its
value modulo 10. -/
def Word.numeric (a x : Word b) : ℕ :=
  horner5 10 (a.b1 % 10) (a.b2 % 10) (a.b3 % 10) (a.b4 % 10) (a.b5 % 10) * 10 ^ 5
    + horner5 10 (x.b1 % 10) (x.b2 % 10) (x.b3 % 10) (x.b4 % 10) (x.b5 % 10)

/-- NUM: the new rA, and the overflow flag. The magnitude is cut modulo `b ^ 5`. The sign stays.
The flag is true when the number is `b ^ 5` or more. The book says that overflow is possible here;
the model reads this as the toggle going on, as for ADD. -/
def Word.num (a x : Word b) : Word b × Bool :=
  (Word.ofMag a.sign (Word.numeric a x), decide (b ^ 5 ≤ Word.numeric a x))

/-- The character code of the decimal digit `d` (30 to 39). -/
def charOf (d : ℕ) : Byte b := byteOf (30 + d % 10)

/-- CHAR: the ten decimal digits of the magnitude of `a`, as character codes in (rA, rX). The signs
stay. The magnitude is below `b ^ 5 ≤ 10 ^ 10`, so ten digits are enough. -/
def Word.char (a x : Word b) : Word b × Word b :=
  let n := a.mag
  (⟨a.sign, charOf (n / 10 ^ 9), charOf (n / 10 ^ 8), charOf (n / 10 ^ 7), charOf (n / 10 ^ 6),
      charOf (n / 10 ^ 5)⟩,
    ⟨x.sign, charOf (n / 10 ^ 4), charOf (n / 10 ^ 3), charOf (n / 10 ^ 2), charOf (n / 10),
      charOf n⟩)

end TAOCP.MIX
