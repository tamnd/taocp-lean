/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-9 [M23]

The laws of exponents of Eq. (5) hold for rational exponents, if they hold for integer exponents. By Eq. (6), `b^(p/q)` is the positive `q`th root of `b^p`. The statement writes this as the predicate `IsRatPow b x r`: `r` is positive and `r^q = b^p`, where `p/q` is `x` in lowest terms. The integer powers are the powers of Mathlib, which meet the laws for integers (see exercise 7). Exercise 8 gives the existence and the uniqueness of the root.

Kind: K1.
-/

namespace TAOCP.S1_2_2.Ex9

/-- `r` is `b^x` by Eq. (6): `r > 0` and `r^q = b^p`, where `x = p/q` in lowest terms. -/
def IsRatPow (b : ℝ) (x : ℚ) (r : ℝ) : Prop :=
  0 < r ∧ r ^ x.den = b ^ x.num

def statement : Prop :=
  ∀ b : ℝ, 0 < b →
    (∀ (x y : ℚ) (r s t : ℝ), IsRatPow b x r → IsRatPow b y s → IsRatPow b (x + y) t → t = r * s) ∧
    (∀ (x y : ℚ) (r u v : ℝ), IsRatPow b x r → IsRatPow r y u → IsRatPow b (x * y) v → u = v)

end TAOCP.S1_2_2.Ex9
