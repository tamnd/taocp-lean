/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Solutions.S1_2_6.Basic
import TAOCP.Problems.S1_2_6.Ex19

/-! # Exercise 1.2.6-19: a solution -/

namespace TAOCP.S1_2_6.Ex19

open fwdDiff in
theorem iter_binom (r : ℕ) : ∀ n : ℤ,
    (Δ_[(1 : ℝ)])^[r] (fun x : ℝ => binom x n) = fun x => binom x (n - r) := by
  induction r with
  | zero => intro n; simp
  | succ r ih =>
    intro n
    rw [Function.iterate_succ_apply]
    have h : Δ_[(1 : ℝ)] (fun x : ℝ => binom x n) = fun x => binom x (n - 1) := by
      funext x
      have := eq9 (x + 1) n
      rw [add_sub_cancel_right] at this
      simp only [fwdDiff]
      linarith
    rw [h, ih]
    funext x
    congr 1
    push_cast
    ring

/-- The solution of exercise 1.2.6-19. -/
theorem solved : statement := by
  intro r s n
  have h := fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun x : ℝ => binom x n) r s
  rw [iter_binom] at h
  beta_reduce at h
  rw [finsum_int_eq_sum_range _ r
    (fun k hk => by simp [binom_of_neg _ hk])
    (fun k hk => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
      rw [binom_natCast, Nat.choose_eq_zero_of_lt (by omega)]
      simp), h]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have e : ((r : ℤ) - k) = ((r - k : ℕ) : ℤ) := by omega
  rw [e, zpow_natCast, binom_natCast, zsmul_eq_mul]
  simp only [nsmul_eq_mul, mul_one]
  push_cast
  ring

end TAOCP.S1_2_6.Ex19
