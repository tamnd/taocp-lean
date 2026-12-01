/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-26 [HM25]

With the assumptions of exercise 25, prove `∑ C(r - t k, k) z ^ k = x ^ (r + 1) / ((t + 1) x - t)` where `z = x ^ (t + 1) - x ^ t`, for `x` close enough to 1. The sum is over natural `k`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex26

def statement : Prop :=
  ∀ r t : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, |x - 1| < ε →
    HasSum (fun k : ℕ => TAOCP.binom (r - t * k) (k : ℤ) * (x ^ (t + 1) - x ^ t) ^ k)
      (x ^ (r + 1) / ((t + 1) * x - t))

end TAOCP.S1_2_6.Ex26
