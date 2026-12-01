/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 1.2.10-4 [M10]

Give a closed formula for the probabilities `p_(n k)` of the coin-tossing experiment, defined by the recurrence (17) of Section 1.2.10 with the start `p_(0 k) = [k = 0]`. The answer is `C(n, k) p^k (1 - p)^(n - k)`. The recurrence is `p_(n+1, k) = p p_(n, k-1) + (1 - p) p_(n, k)`, with the first term absent for `k = 0`. The statement says that every table of numbers with this recurrence and start is given by the formula.

Kind: K3.
-/

namespace TAOCP.S1_2_10.Ex4

/-- The closed formula. The power `n - k` is `0` when `k > n`, where the binomial coefficient is `0`, so the truncation does not matter. -/
def answer (p : ℝ) (n k : ℕ) : ℝ := (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

def statement : Prop :=
  ∀ (p : ℝ) (f : ℕ → ℕ → ℝ),
    (∀ k, f 0 k = if k = 0 then 1 else 0) →
    (∀ n k, f (n + 1) k = (if k = 0 then 0 else p * f n (k - 1)) + (1 - p) * f n k) →
    ∀ n k, f n k = answer p n k

end TAOCP.S1_2_10.Ex4
