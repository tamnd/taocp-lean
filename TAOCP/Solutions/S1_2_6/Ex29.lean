/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex29

/-! # Exercise 1.2.6-29: a solution -/

namespace TAOCP.S1_2_6.Ex29

/-- The solution of exercise 1.2.6-29. -/
theorem solved : statement := by
  intro r b
  set f : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (r + 1), b j * x ^ j with hf
  have h := fwdDiff_iter_eq_sum_shift (1 : ℝ) f r 0
  have hd : (fwdDiff (1 : ℝ))^[r] f = fun _ => (r.factorial : ℝ) * b r := by
    have e : f = ∑ j ∈ Finset.range (r + 1), b j • (fun x : ℝ => x ^ j) := by
      funext x
      simp [hf, Finset.sum_apply]
    rw [e, fwdDiff_iter_finsetSum, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [fwdDiff_iter_const_smul, fwdDiff_iter_eq_factorial]
      funext x
      simp [mul_comm]
    · intro j hj
      rw [fwdDiff_iter_const_smul, fwdDiff_iter_pow_eq_zero_of_lt (Finset.mem_range.1 hj)]
      simp
  rw [hd] at h
  beta_reduce at h
  rw [h]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [binom_natCast, zsmul_eq_mul]
  simp only [zero_add, nsmul_eq_mul, mul_one, hf]
  push_cast
  ring

end TAOCP.S1_2_6.Ex29
