/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-7 [M21]

Let `T(m, n) = H_m + H_n - H_(m n)`. Show that for positive `m` and `n`, `T` does not increase when `m` or `n` increases. Find the minimum and maximum of `T(m, n)`. The maximum is `T(1, 1) = 1`. The value `γ` is the greatest lower bound, and `T` never takes it, so the statement says that `γ` is the infimum.

(a) `T(m + 1, n) ≤ T(m, n)` and `T(m, n + 1) ≤ T(m, n)`.
(b) The infimum and the maximum, as a pair.

Kinds: (a) K1, (b) K3.
-/

namespace TAOCP.S1_2_7.Ex7

/-- `T(m, n) = H_m + H_n - H_(m n)`, with real values. -/
noncomputable def T (m n : ℕ) : ℝ :=
  ((harmonic m : ℚ) : ℝ) + ((harmonic n : ℚ) : ℝ) - ((harmonic (m * n) : ℚ) : ℝ)

namespace a

def statement : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → T (m + 1) n ≤ T m n ∧ T m (n + 1) ≤ T m n

end a

namespace b

/-- The infimum and the maximum of `T`. -/
noncomputable def answer : ℝ × ℝ := (Real.eulerMascheroniConstant, 1)

def statement : Prop :=
  IsGLB {t : ℝ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ t = T m n} answer.1 ∧
    IsGreatest {t : ℝ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ t = T m n} answer.2

end b

end TAOCP.S1_2_7.Ex7
