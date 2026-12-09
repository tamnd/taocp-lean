/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_1

/-!
# Exercise 3.3.1-10 [20]

What happens to the chi-square statistic (6) when every observation is counted twice, so that the `n` observations are treated as `2n` with the counts `2 Y_s`? The statement says that `V` doubles, for any probabilities and counts in `k` categories.

Kind: K1.
-/

namespace TAOCP.S3_3_1.Ex10

def statement : Prop :=
  ∀ (k : ℕ) (n : ℝ) (p Y : Fin k → ℝ),
    chiSquare (2 * n) p (fun s => 2 * Y s) = 2 * chiSquare n p Y

end TAOCP.S3_3_1.Ex10
