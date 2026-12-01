/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-57 [M22]

Stirling wrote `ln n! = a_1 n + a_2 n (n - 1) + ...`, a sum that is finite for each natural `n`, as in Eq. (12) of Section 1.2.5. Show that the coefficient `a_m` is `((-1) ^ m / m!) ∑_{k > 1} (-1) ^ k C(m - 1, k - 1) ln k`, for `m ≥ 1`. The sum over `k > 1` has only the terms `2 ≤ k ≤ m`. The statement takes any real sequence `a` with `ln n! = ∑_{m ≥ 1} a_m n (n - 1) ... (n - m + 1)` for all natural `n`.

Kind: K1.
-/

namespace TAOCP.S1_2_6.Ex57

/-- In `m - 1` and `k - 1` the subtraction on `ℕ` does not truncate, because `m ≥ 1` and `k ≥ 2`. -/
def statement : Prop :=
  ∀ a : ℕ → ℝ,
    (∀ n : ℕ, Real.log (n.factorial : ℝ) = ∑' m : ℕ, a (m + 1) * fallingPow (n : ℝ) (m + 1)) →
    ∀ m : ℕ, 1 ≤ m →
      a m = (-1) ^ m / (m.factorial : ℝ) *
        ∑ k ∈ Finset.Icc 2 m, (-1 : ℝ) ^ k * ((m - 1).choose (k - 1) : ℝ) * Real.log k

end TAOCP.S1_2_6.Ex57
