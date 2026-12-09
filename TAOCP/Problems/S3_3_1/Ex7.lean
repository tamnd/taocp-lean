/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_1

/-!
# Exercise 3.3.1-7 [M15]

Show that `K_n^+` and `K_n^-` are never negative, and find the largest value that `K_n^+` can take. The statement writes `n = m + 1` and uses the definitions (11) for a continuous distribution function `F`, that is, a monotone continuous function with values in `[0, 1]`, and any sample `x` of size `n`. The largest value is `√n`; it is attained, for example, by the uniform distribution and a sample of zeros.

Kind: K1.
-/

namespace TAOCP.S3_3_1.Ex7

def statement : Prop :=
  ∀ m : ℕ,
    (∀ (F : ℝ → ℝ) (x : Fin (m + 1) → ℝ), Monotone F → Continuous F →
      (∀ t, 0 ≤ F t ∧ F t ≤ 1) → 0 ≤ ksPlusSup F x ∧ 0 ≤ ksMinusSup F x) ∧
    IsGreatest {k | ∃ (F : ℝ → ℝ) (x : Fin (m + 1) → ℝ), Monotone F ∧ Continuous F ∧
      (∀ t, 0 ≤ F t ∧ F t ≤ 1) ∧ k = ksPlusSup F x} (√((m + 1 : ℕ) : ℝ))

end TAOCP.S3_3_1.Ex7
