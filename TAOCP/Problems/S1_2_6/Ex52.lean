/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-52 [HM11]

Prove that Abel's binomial formula (16) is not always valid when `n` is not a nonnegative integer, by evaluating the right side for `n = x = -1`, `y = z = 1`. The right side, summed over `k ≥ 0` with `C(-1, k)`, converges to `π ^ 2 / 6`, while the left side `(x + y) ^ n = 0 ^ (-1)` is not a real number. The statement says that the series converges to `π ^ 2 / 6`, and that the series does not converge to the value `0 ^ (-1)` that Lean assigns to the left side.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex52

def statement : Prop :=
  let f : ℕ → ℝ := fun k =>
    binom (-1 : ℝ) k * (-1) * (-1 - (k : ℝ) * 1) ^ ((k : ℤ) - 1) * (1 + (k : ℝ) * 1) ^ ((-1 : ℤ) - k)
  HasSum f (Real.pi ^ 2 / 6) ∧ ¬ HasSum f (((-1 : ℝ) + 1) ^ (-1 : ℤ))

end TAOCP.S1_2_6.Ex52
