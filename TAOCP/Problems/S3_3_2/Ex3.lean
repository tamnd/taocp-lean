/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-3 [M20]

In the gap test, each value falls in the range with probability `p`, independently of the others. How many values are examined, on average, until `n` gaps have been found, and what is the standard deviation? The statement writes `n = m + 1`. The `n`th value in the range is value number `m + 1 + k` with probability `waitProb m p k = C(m + k, k) p ^ (m + 1) (1 - p) ^ k`, since the last value examined is in the range and exactly `m` of the `m + k` values before it are. The statement says that these probabilities add up to `1`, that the mean is `n / p`, and that the variance is the square of `√(n (1 - p)) / p`, for `0 < p ≤ 1`.

Kind: K1.
-/

namespace TAOCP.S3_3_2.Ex3

def statement : Prop :=
  ∀ (m : ℕ) (p : ℝ), 0 < p → p ≤ 1 →
    HasSum (waitProb m p) 1 ∧
    HasSum (fun k => ((m : ℝ) + 1 + k) * waitProb m p k) ((m + 1) / p) ∧
    HasSum (fun k => ((m : ℝ) + 1 + k - (m + 1) / p) ^ 2 * waitProb m p k)
      ((Real.sqrt ((m + 1) * (1 - p)) / p) ^ 2)

end TAOCP.S3_3_2.Ex3
