/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-47 [M21]

For an integer `k`, show that `C(r, k) C(r - 1/2, k) = C(2r, k) C(2r - k, k) / 4 ^ k = C(2r, 2k) C(2k, k) / 4 ^ k`, for every real `r`. Give a simpler formula for `r = -1/2`. The answer is `C(-1/2, k) = (-1/4) ^ k C(2k, k)`, where both sides are `0` for `k < 0`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex47

/-- The value of `C(-1/2, k)`. -/
noncomputable def answer (k : ℤ) : ℝ := (-1 / 4 : ℝ) ^ k * binom (2 * (k : ℝ)) k

def statement : Prop :=
  (∀ (r : ℝ) (k : ℤ),
    binom r k * binom (r - 1 / 2) k = binom (2 * r) k * binom (2 * r - k) k / 4 ^ k ∧
      binom (2 * r) k * binom (2 * r - k) k / 4 ^ k = binom (2 * r) (2 * k) * binom (2 * (k : ℝ)) k / 4 ^ k) ∧
    ∀ k : ℤ, binom (-1 / 2 : ℝ) k = answer k

end TAOCP.S1_2_6.Ex47
