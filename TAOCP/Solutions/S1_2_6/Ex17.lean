/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Solutions.S1_2_6.Basic
import TAOCP.Problems.S1_2_6.Ex17

/-! # Exercise 1.2.6-17: a solution -/

namespace TAOCP.S1_2_6.Ex17

/-- The solution of exercise 1.2.6-17. -/
theorem solved : statement := by
  intro r s n
  rcases lt_or_ge n 0 with hn | hn
  · have h0 : ∀ k : ℤ, binom r k * binom s (n - k) = 0 := by
      intro k
      by_cases hk : k < 0
      · simp [binom_of_neg r hk]
      · rw [binom_of_neg s (by omega)]; simp
    simp [h0, binom_of_neg (r + s) hn]
  · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [finsum_int_eq_sum_range _ N (fun k hk => by simp [binom_of_neg r hk])
      (fun k hk => by rw [binom_of_neg s (by omega)]; simp)]
    exact eq21 r s N

end TAOCP.S1_2_6.Ex17
