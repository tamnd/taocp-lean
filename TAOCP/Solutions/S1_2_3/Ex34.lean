/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Solutions.S1_2_3.Ex33
import TAOCP.Problems.S1_2_3.Ex34

/-! # Exercise 1.2.3-34: a solution -/

namespace TAOCP.S1_2_3.Ex34

open Polynomial in
/-- The solution of exercise 1.2.3-34. -/
theorem solved : statement := by
  intro n m x hm hmn
  have hmem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hm, hmn⟩
  have hcard : (Finset.Icc 1 n).card = n := by simp
  set P : ℝ[X] := ∏ r ∈ (Finset.Icc 1 n).erase m, (X - C ((r : ℝ) - x)) with hP
  have hmon : P.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hdeg : P.natDegree = n - 1 := by
    rw [hP, natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hmem, hcard]
  have hlt : P.degree < ((Finset.Icc 1 n).card : WithBot ℕ) := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg, hcard]
    exact_mod_cast (by omega : n - 1 < n)
  have hinj : Set.InjOn (fun k : ℕ => (k : ℝ)) (Finset.Icc 1 n : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective (R := ℝ) h
  have := TAOCP.S1_2_3.Ex33.lagrange_coeff (Finset.Icc 1 n) (fun k : ℕ => (k : ℝ)) hinj P hlt
  rw [hcard, ← hdeg] at this
  rw [hmon.coeff_natDegree] at this
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hP, eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  simp
  ring

end TAOCP.S1_2_3.Ex34
