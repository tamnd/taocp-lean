/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-66 [HM30]

Let `x`, `y`, `z` be real numbers with `C(x, n) = C(y, n) + C(z, n - 1)`, where `x ≥ n - 1`, `y ≥ n - 1`, `z > n - 2` and `n ≥ 2` is an integer. Prove that `C(x, n - 1) ≤ C(y, n - 1) + C(z, n - 2)` if and only if `y ≥ z`, and that `C(x, n + 1) ≤ C(y, n + 1) + C(z, n)` if and only if `y ≤ z`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex66

def statement : Prop :=
  ∀ (n : ℕ) (x y z : ℝ), 2 ≤ n → (n : ℝ) - 1 ≤ x → (n : ℝ) - 1 ≤ y → (n : ℝ) - 2 < z →
    binom x n = binom y n + binom z ((n : ℤ) - 1) →
      (binom x ((n : ℤ) - 1) ≤ binom y ((n : ℤ) - 1) + binom z ((n : ℤ) - 2) ↔ z ≤ y) ∧
        (binom x ((n : ℤ) + 1) ≤ binom y ((n : ℤ) + 1) + binom z n ↔ y ≤ z)

end TAOCP.S1_2_6.Ex66
