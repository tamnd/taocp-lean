/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_1

/-!
# Exercise 3.3.1-13 [M24]

Prove that the formulas (13) give the same values as the definitions (11) with a supremum. The statement writes `n = m + 1`, takes a sorted sample `x` and a continuous distribution function `F` (a monotone continuous function with values in `[0, 1]`), and says that `ksPlusSup F x = ksPlus F x` and `ksMinusSup F x = ksMinus F x`.

Kind: K1.
-/

namespace TAOCP.S3_3_1.Ex13

def statement : Prop :=
  ∀ (m : ℕ) (F : ℝ → ℝ) (x : Fin (m + 1) → ℝ), Monotone x → Monotone F → Continuous F →
    (∀ t, 0 ≤ F t ∧ F t ≤ 1) →
    ksPlusSup F x = ksPlus F x ∧ ksMinusSup F x = ksMinus F x

end TAOCP.S3_3_1.Ex13
