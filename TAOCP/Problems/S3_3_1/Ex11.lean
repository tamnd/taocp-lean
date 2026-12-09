/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_1

/-!
# Exercise 3.3.1-11 [10]

What happens to the statistics `K_n^+` and `K_n^-` of (11) when every observation is used twice? The doubled sample is `Fin.append x x`, of size `2n`. The statement says that both statistics are multiplied by `√2`, for any function `F` and any sample.

Kind: K1.
-/

namespace TAOCP.S3_3_1.Ex11

def statement : Prop :=
  ∀ (n : ℕ) (F : ℝ → ℝ) (x : Fin n → ℝ),
    ksPlusSup F (Fin.append x x) = √2 * ksPlusSup F x ∧
    ksMinusSup F (Fin.append x x) = √2 * ksMinusSup F x

end TAOCP.S3_3_1.Ex11
