/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Solutions.S1_2_6.Helpers
import TAOCP.Problems.S1_2_6.Ex54

/-! # Exercise 1.2.6-54: a solution -/

namespace TAOCP.S1_2_6.Ex54

open Finset

/-- The solution of exercise 1.2.6-54. -/
theorem solved : statement := by
  intro N
  have h1 : pascal N * answer N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [pascal, answer]
    have hz : ∀ k : ℕ, (i : ℕ) < k →
        ((i : ℕ).choose k : ℤ) * ((-1) ^ (k + (j : ℕ)) * (k.choose j : ℤ)) = 0 := by
      intro k hk; rw [Nat.choose_eq_zero_of_lt hk]; simp
    rw [sum_fin_eq_sum_range N i i.2
      (fun k => ((i : ℕ).choose k : ℤ) * ((-1) ^ (k + (j : ℕ)) * (k.choose j : ℤ))) hz]
    have e : ∑ k ∈ range ((i : ℕ) + 1), ((i : ℕ).choose k : ℤ) * ((-1) ^ (k + (j : ℕ)) * (k.choose j : ℤ))
        = ∑ k ∈ range ((i : ℕ) + 1), (-1 : ℤ) ^ (k + (j : ℕ)) * ((i : ℕ).choose k : ℤ) * (k.choose j : ℤ) :=
      sum_congr rfl (fun k _ => by ring)
    rw [e, sum_signed_choose_choose]
    simp [Fin.ext_iff]
  exact ⟨h1, mul_eq_one_comm.1 h1⟩

end TAOCP.S1_2_6.Ex54
