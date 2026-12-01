/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-29 [M20]

Eq. (34) is a special case of the identity of exercise 1.2.3-33. The formal core is Eq. (34) itself: for a natural `r` and reals `b_0, ..., b_r`, `∑ C(r, k) (-1) ^ (r - k) (b_0 + b_1 k + ... + b_r k ^ r) = r! b_r`, the sum over `0 ≤ k ≤ r`. The exponent `r - k` does not truncate since `k ≤ r`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex29

def statement : Prop :=
  ∀ (r : ℕ) (b : ℕ → ℝ),
    ∑ k ∈ Finset.range (r + 1),
        TAOCP.binom (r : ℝ) (k : ℤ) * (-1 : ℝ) ^ (r - k) *
          ∑ j ∈ Finset.range (r + 1), b j * (k : ℝ) ^ j =
      (r.factorial : ℝ) * b r

end TAOCP.S1_2_6.Ex29
