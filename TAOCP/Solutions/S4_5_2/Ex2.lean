/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_5_2.Ex2

/-! # Exercise 4.5.2-2: a solution -/

namespace TAOCP.S4_5_2.Ex2

/-- The greatest common divisor of `u` and a product divides the product of the greatest common
divisors. -/
theorem gcd_prod_dvd {ι : Type*} (s : Finset ι) (u : ℕ) (v : ι → ℕ) :
    Nat.gcd u (∏ i ∈ s, v i) ∣ ∏ i ∈ s, Nat.gcd u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (gcd_mul_dvd_mul_gcd u (v a) (∏ i ∈ s, v i)).trans (mul_dvd_mul_left _ ih)

/-- The solution of exercise 4.5.2-2. -/
theorem solved : statement := by
  intro n u v h
  have := gcd_prod_dvd Finset.univ u v
  rwa [Nat.gcd_eq_left h] at this

end TAOCP.S4_5_2.Ex2
