/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_1

/-!
# Exercise 3.4.1-17 [M24]

The geometric law takes the value `n ≥ 1` with probability `(1 - p)^(n - 1) p`, for
`0 < p ≤ 1`. Find (a) its distribution function, (b) its generating function, and (c) its mean
and standard deviation. The answers: (a) `1 - (1 - p)^⌊x⌋` for `x ≥ 0`; (b) `p z / (1 - (1 - p) z)`;
(c) mean `1 / p` and variance `(1 - p) / p²`, so the standard deviation is `√(1 - p) / p`. The
series are indexed by `n - 1`, and the generating function is stated where the series converges.

Kind: K3 for each part.
-/

namespace TAOCP.S3_4_1.Ex17

open Finset

def statement : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 →
    (∀ x : ℝ, 0 ≤ x →
      -- `n ≥ 1` on `Icc 1 ⌊x⌋₊`, so `n - 1` does not truncate
      ∑ n ∈ Icc 1 ⌊x⌋₊, (1 - p) ^ (n - 1) * p = 1 - (1 - p) ^ ⌊x⌋₊) ∧
    (∀ z : ℝ, |(1 - p) * z| < 1 →
      HasSum (fun n : ℕ => (1 - p) ^ n * p * z ^ (n + 1)) (p * z / (1 - (1 - p) * z))) ∧
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * ((1 - p) ^ n * p)) (1 / p) ∧
    HasSum (fun n : ℕ => ((n : ℝ) + 1 - 1 / p) ^ 2 * ((1 - p) ^ n * p)) ((1 - p) / p ^ 2)

end TAOCP.S3_4_1.Ex17
