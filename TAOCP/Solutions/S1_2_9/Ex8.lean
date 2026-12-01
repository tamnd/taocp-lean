/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_9
import TAOCP.Problems.S1_2_9.Ex8

/-! # Exercise 1.2.9-8: a solution -/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace TAOCP.S1_2_9.Ex8

/-- The solution of exercise 1.2.9-8. -/
theorem solved : statement := by
  have h := Nat.Partition.hasProd_genFun (R := ℚ) (fun _ _ => (1 : ℚ))
  have hg : Nat.Partition.genFun (fun _ _ => (1 : ℚ)) =
      ogf (fun n => (Fintype.card (Nat.Partition n) : ℚ)) := by
    ext n
    simp [Nat.Partition.coeff_genFun]
  have hterm : ∀ i : ℕ, (1 : ℚ⟦X⟧) +
      ∑' j : ℕ, (1 : ℚ) • (X : ℚ⟦X⟧) ^ ((i + 1) * (j + 1)) = answer (i + 1) := by
    intro i
    have hc : constantCoeff ((X : ℚ⟦X⟧) ^ (i + 1)) = 0 := by simp
    have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hc
    have h1 : ∑' n : ℕ, ((X : ℚ⟦X⟧) ^ (i + 1)) ^ n =
        1 + ∑' j : ℕ, (1 : ℚ) • (X : ℚ⟦X⟧) ^ ((i + 1) * (j + 1)) := by
      rw [hs.tsum_eq_zero_add]
      simp [pow_mul]
    have h2 := WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hc
    rw [← h1, answer]
    symm
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
    rw [mul_comm]
    exact h2
  show HasProd (fun i : ℕ => answer (i + 1)) (ogf _)
  rw [← hg]
  convert h using 2 with i
  exact (hterm i).symm

end TAOCP.S1_2_9.Ex8
