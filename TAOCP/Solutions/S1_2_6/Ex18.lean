/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Solutions.S1_2_6.Basic
import TAOCP.Solutions.S1_2_6.Ex17
import TAOCP.Problems.S1_2_6.Ex18

/-! # Exercise 1.2.6-18: a solution -/

namespace TAOCP.S1_2_6.Ex18

/-- The solution of exercise 1.2.6-18. -/
theorem solved : statement := by
  intro r s m n
  have h17 := Ex17.solved
  have s1 : ∑ᶠ k : ℤ, binom (r : ℝ) (m + k) * binom s (n + k) =
      ∑ᶠ j : ℤ, binom (r : ℝ) j * binom s ((n - m) + j) := by
    conv_rhs => rw [← finsum_comp_equiv (Equiv.addLeft m)]
    refine finsum_congr (fun k => ?_)
    simp only [Equiv.coe_addLeft]
    have : n - m + (m + k) = n + k := by ring
    rw [this]
  have s2 : ∑ᶠ j : ℤ, binom (r : ℝ) j * binom s ((n - m) + j) =
      ∑ᶠ i : ℤ, binom (r : ℝ) i * binom s (((n - m) + r) - i) := by
    rw [← finsum_comp_equiv (Equiv.subLeft (r : ℤ))]
    refine finsum_congr (fun i => ?_)
    simp only [Equiv.subLeft_apply]
    have : n - m + ((r : ℤ) - i) = n - m + r - i := by ring
    rw [this, ← eq6 r i]
  rw [s1, s2, h17 (r : ℝ) s (n - m + r)]
  congr 1
  ring

end TAOCP.S1_2_6.Ex18
