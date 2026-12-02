/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_6_1.Ex1
import TAOCP.V2.S4_6_1

namespace TAOCP.S4_6_1.Ex1

open Polynomial

theorem solved : statement := by
  intro q r h hr
  have hv : (2 * X ^ 3 + 2 * X ^ 2 - X + 3 : ℤ[X]).degree = 3 := by compute_degree!
  have hr0 : (28 * X ^ 2 + 4 * X + 8 : ℤ[X]).degree < 3 := by
    have : (28 * X ^ 2 + 4 * X + 8 : ℤ[X]).degree = 2 := by compute_degree!
    rw [this]; decide
  have h0 : (2 : ℤ[X]) ^ 4 * (X ^ 6 + X ^ 5 - X ^ 4 + 2 * X ^ 3 + 3 * X ^ 2 - X + 2) =
      (8 * X ^ 3 - 4 * X + 8) * (2 * X ^ 3 + 2 * X ^ 2 - X + 3) +
        (28 * X ^ 2 + 4 * X + 8) := by ring
  have hne : (2 * X ^ 3 + 2 * X ^ 2 - X + 3 : ℤ[X]) ≠ 0 := by
    intro h'; rw [h', degree_zero] at hv; exact absurd hv (by simp)
  exact division_unique _ q r _ _ hne (by rw [← h, h0]) (by rwa [hv]) (by rwa [hv])

end TAOCP.S4_6_1.Ex1
