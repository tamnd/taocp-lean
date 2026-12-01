/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_10

/-!
# Exercise 1.2.10-3 [M15]

Give the minimum, maximum, average and standard deviation of the number `A` of executions of step M4 when Algorithm M runs on 1000 distinct entries in random order, as decimals. The answer is `(0, 999, 6.485, 2.417)`, each decimal good to 3 places. The statement uses the law `p_(n k)` of `A` for `n = 1000`: the least and the largest value of `A` that occur with positive probability, the mean, and the square root of the variance, each within `0.0005` of the decimal.

Kind: K3.
-/

namespace TAOCP.S1_2_10.Ex3

open TAOCP.S1_2_10

/-- The minimum, the maximum, the average and the standard deviation, as decimals. -/
def answer : ℕ × ℕ × ℚ × ℚ := (0, 999, 6485 / 1000, 2417 / 1000)

def statement : Prop :=
  (prob 1000 answer.1 ≠ 0 ∧ ∀ k, prob 1000 k ≠ 0 → answer.1 ≤ k) ∧
  (prob 1000 answer.2.1 ≠ 0 ∧ ∀ k, prob 1000 k ≠ 0 → k ≤ answer.2.1) ∧
  |(∑ k ∈ Finset.range 1000, (k : ℚ) * prob 1000 k) - answer.2.2.1| ≤ 1 / 2000 ∧
  |Real.sqrt (∑ k ∈ Finset.range 1000,
      ((k : ℝ) - ((∑ j ∈ Finset.range 1000, (j : ℚ) * prob 1000 j : ℚ) : ℝ)) ^ 2 * (prob 1000 k : ℝ))
    - (answer.2.2.2 : ℝ)| ≤ 1 / 2000

end TAOCP.S1_2_10.Ex3
