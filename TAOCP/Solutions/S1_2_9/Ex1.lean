/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_9
import TAOCP.Problems.S1_2_9.Ex1

/-! # Exercise 1.2.9-1: a solution -/

open PowerSeries

namespace TAOCP.S1_2_9.Ex1

/-- The solution of exercise 1.2.9-1. -/
theorem solved : statement := by
  refine ⟨by simp [answer], ?_⟩
  have h2 := geom_mul 2
  have h3 := geom_mul 3
  have e : ogf (fun n : ℕ => (2 : ℚ) ^ n + 3 ^ n) = geom 2 + geom 3 := by
    ext n; simp [geom]
  simp only [answer, e, map_ofNat] at h2 h3 ⊢
  linear_combination (1 - 3 * X) * h2 + (1 - 2 * X) * h3

end TAOCP.S1_2_9.Ex1
