/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_5.Ex15

/-! # Exercise 1.2.5-15: a solution -/

namespace TAOCP.S1_2_5.Ex15

/-- The solution of exercise 1.2.5-15. -/
theorem solved : statement := by
  intro n
  have h1 : ∀ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (((i : ℕ) + 1) * ((σ i : ℕ) + 1)) =
      (n.factorial) ^ 2 := by
    intro σ
    rw [Finset.prod_mul_distrib]
    have h0 : ∏ i : Fin n, ((i : ℕ) + 1) = n.factorial := by
      rw [Fin.prod_univ_eq_prod_range (fun i => i + 1) n, Finset.prod_range_add_one_eq_factorial]
    have h2 : ∏ i : Fin n, ((σ i : ℕ) + 1) = n.factorial := by
      rw [Equiv.prod_comp σ (fun i : Fin n => (i : ℕ) + 1), h0]
    rw [h0, h2]; ring
  simp only [permanent, Matrix.of_apply, h1, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul, answer]
  ring

end TAOCP.S1_2_5.Ex15
