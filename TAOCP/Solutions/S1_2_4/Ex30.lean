/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex30

/-! # Exercise 1.2.4-30: a solution -/

namespace TAOCP.S1_2_4.Ex30

/-- The solution of exercise 1.2.4-30. -/
theorem solved : statement := by
  have hphi : ∀ n, phi n = Nat.totient n := by
    intro n
    unfold phi Nat.totient
    congr 1
    apply Finset.filter_congr
    intro k _
    rw [Nat.coprime_comm]
  refine ⟨fun r s _ _ hc => by rw [hphi, hphi, hphi]; exact Nat.totient_mul hc, ?_⟩
  rw [hphi]
  have : (1000000 : ℕ) = 2 ^ 6 * 5 ^ 6 := by norm_num
  rw [this, Nat.totient_mul (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num),
    Nat.totient_prime_pow (by norm_num) (by norm_num)]
  simp [answer]

end TAOCP.S1_2_4.Ex30
