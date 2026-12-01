/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_9
import TAOCP.Solutions.S1_2_9.Basic
import TAOCP.Problems.S1_2_9.Ex10

/-! # Exercise 1.2.9-10: a solution -/

open PowerSeries

namespace TAOCP.S1_2_9.Ex10

/-- The coefficients of the generating function are the elementary symmetric functions. -/
theorem coeff_answer {ι : Type} (s : Finset ι) (x : ι → ℚ) (m : ℕ) :
    coeff m (answer s x) = e s x m := by
  classical
  have h1 : answer s x = ∑ t ∈ s.powerset, C (∏ i ∈ t, x i) * X ^ t.card := by
    rw [answer, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod]
  rw [h1, map_sum]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [e, Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : t.card = m
  · subst h; simp
  · have h' : m ≠ t.card := fun e => h e.symm
    simp [h, h']

/-- The derivative of the generating function. -/
theorem derivative_answer {ι : Type} (s : Finset ι) (x : ι → ℚ) :
    d⁄dX (answer s x) = answer s x * mk (fun k => (-1 : ℚ) ^ k * powSum s x (k + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext n; simp [answer, powSum]
  | insert a s ha ih =>
    have hT : (mk fun k => (-1 : ℚ) ^ k * powSum (insert a s) x (k + 1)) =
        (mk fun k => (-1 : ℚ) ^ k * powSum s x (k + 1)) + C (x a) * geom (-x a) := by
      ext k
      simp [powSum, Finset.sum_insert ha, geom, mul_add, pow_succ]
      ring
    have hg : geom (-x a) * (1 + C (x a) * X) = 1 := by
      simpa [map_neg] using geom_mul (-x a)
    have hd : d⁄dX (1 + C (x a) * X : ℚ⟦X⟧) = C (x a) := by
      simp [Derivation.leibniz]
    simp only [answer] at ih ⊢
    rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, hT, hd]
    linear_combination (-((∏ i ∈ s, (1 + C (x i) * X)) * C (x a))) * hg

/-- The solution of exercise 1.2.9-10. -/
theorem solved : statement := by
  intro ι s x
  have newton : ∀ m : ℕ, ((m : ℚ) + 1) * e s x (m + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (-1 : ℚ) ^ p.2 * e s x p.1 * powSum s x (p.2 + 1) := by
    intro m
    have h := congrArg (coeff m) (derivative_answer s x)
    rw [coeff_derivative, coeff_mul] at h
    simp only [coeff_mk, coeff_answer] at h
    rw [mul_comm ((m : ℚ) + 1), h]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e0 : e s x 0 = 1 := by simp [e]
  have formula : ∀ m : ℕ, e s x m = ∑ p : Nat.Partition m, answerTerm s x p := by
    intro m
    refine (partition_formula (fun j => (-1 : ℚ) ^ (j + 1) * powSum s x j) (e s x) e0
      (fun m => ?_) m).trans rfl
    rw [newton m]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  refine ⟨fun m => coeff_answer s x m, formula, ?_⟩
  have n0 := newton 0
  have n1 := newton 1
  have n2 := newton 2
  have n3 := newton 3
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, e0] at n0 n1 n2 n3
  norm_num at n0 n1 n2 n3
  have h2 : e s x 2 = (powSum s x 1 ^ 2 - powSum s x 2) / 2 := by
    linear_combination (1 / 2) * n1 + (powSum s x 1 / 2) * n0
  rw [n0, h2] at n2
  have h3 : e s x 3 = (powSum s x 1 ^ 3 - 3 * powSum s x 1 * powSum s x 2 + 2 * powSum s x 3) / 6 := by
    linear_combination (1 / 3) * n2
  rw [n0, h2, h3] at n3
  simp only [answerE, Prod.mk.injEq]
  refine ⟨n0, h2, h3, ?_⟩
  linear_combination (1 / 4) * n3

end TAOCP.S1_2_9.Ex10
