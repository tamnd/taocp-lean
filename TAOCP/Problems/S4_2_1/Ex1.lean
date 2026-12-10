/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_1

/-!
# Exercise 4.2.1-1 [10]

Represent Avogadro's number `N = 6.02214 × 10^23` and Planck's constant `h = 6.6261 × 10^(-27)`,
the constants of Eq. (3), in base `100`, excess `50`, four-digit floating point notation. The
answer is `(62, +.60221400)` for `N` and `(37, +.66261000)` for `h`, the fraction written with
four base-`100` digits, that is, eight decimal digits. The statement says that these are the only
normalized representations: a pair `(e, f)` with `f` a normalized four-digit base-`100` fraction
has the value of the constant exactly when it is the pair of the answer.

Kind: K3.
-/

namespace TAOCP.S4_2_1.Ex1

def statement : Prop :=
  (∀ (e : ℤ) (f : ℚ), Normalized 100 4 f →
      (val 100 50 (e, f) = 602214 * 10 ^ 18 ↔ (e, f) = ((62 : ℤ), (60221400 / 100 ^ 4 : ℚ)))) ∧
    ∀ (e : ℤ) (f : ℚ), Normalized 100 4 f →
      (val 100 50 (e, f) = 66261 / 10 ^ 31 ↔ (e, f) = ((37 : ℤ), (66261000 / 100 ^ 4 : ℚ)))

end TAOCP.S4_2_1.Ex1
