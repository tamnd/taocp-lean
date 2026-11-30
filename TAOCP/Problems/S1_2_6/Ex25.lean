/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-25 [HM30]

Let `A_n(x, t)` be the polynomial of Example 4, with `A_n(x, t) = C(x - n t, n) x / (x - n t)` for `x ≠ n t`. Let `z = x ^ (t + 1) - x ^ t`. Prove that `∑ A_k(r, t) z ^ k = x ^ r` when `x` is close enough to 1. The statement says that, for real `r` and `t`, there is a `ε > 0` such that the series converges to `x ^ r` for all `x` with `|x - 1| < ε`. The first part checks the definition `A` against the formula for `x ≠ n t`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex25

/-- The polynomial `A_n(x, t)` of Example 4. For `n = 0` it is `1`. For `n ≥ 1` it is `(x / n) C(x - n t - 1, n - 1)`, which is the polynomial `C(x - n t, n) x / (x - n t)` after the factor `x - n t` is cancelled. -/
noncomputable def A (n : ℕ) (x t : ℝ) : ℝ :=
  if n = 0 then 1 else x / n * TAOCP.binom (x - n * t - 1) ((n : ℤ) - 1)

def statement : Prop :=
  (∀ (n : ℕ) (x t : ℝ), x ≠ n * t → A n x t = TAOCP.binom (x - n * t) (n : ℤ) * (x / (x - n * t))) ∧
    ∀ r t : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, |x - 1| < ε →
      HasSum (fun k : ℕ => A k r t * (x ^ (t + 1) - x ^ t) ^ k) (x ^ r)

end TAOCP.S1_2_6.Ex25
