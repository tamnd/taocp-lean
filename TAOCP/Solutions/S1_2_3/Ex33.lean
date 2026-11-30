/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex33

/-! # Exercise 1.2.3-33: a solution -/

namespace TAOCP.S1_2_3.Ex33

open Polynomial in
/-- The coefficient of `X^(#s - 1)` of a polynomial of degree less than `#s` is a sum over `s` of
the values at the nodes, divided by the products of the differences of the nodes. -/
theorem lagrange_coeff {ι K : Type*} [Field K] [DecidableEq ι] (s : Finset ι) (v : ι → K)
    (hv : Set.InjOn v s) (P : K[X]) (hP : P.degree < s.card) :
    P.coeff (s.card - 1) = ∑ i ∈ s, P.eval (v i) / ∏ j ∈ s.erase i, (v i - v j) := by
  conv_lhs => rw [Lagrange.eq_interpolate hv hP]
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [coeff_C_mul]
  have hb : Lagrange.basis s v i =
      C (∏ j ∈ s.erase i, (v i - v j)⁻¹) * ∏ j ∈ s.erase i, (X - C (v j)) := by
    rw [Lagrange.basis, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Lagrange.basisDivisor]
  rw [hb, coeff_C_mul]
  have hmon : (∏ j ∈ s.erase i, (X - C (v j))).Monic :=
    monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hdeg : (∏ j ∈ s.erase i, (X - C (v j))).natDegree = s.card - 1 := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp [Finset.card_erase_of_mem hi]
  have h1 : (∏ j ∈ s.erase i, (X - C (v j))).coeff (s.card - 1) = 1 := by
    rw [← hdeg]; exact hmon
  rw [h1, Finset.prod_inv_distrib]
  simp [div_eq_mul_inv]

open Polynomial in
/-- The solution of exercise 1.2.3-33. -/
theorem solved : statement := by
  intro K _ n x hn hx
  dsimp only
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hinj : Set.InjOn x (Finset.univ : Finset (Fin n)) := fun a _ b _ h => hx h
  have key : ∀ P : K[X], P.degree < n → P.coeff (n - 1) =
      ∑ j, P.eval (x j) / ∏ k ∈ Finset.univ.erase j, (x j - x k) := by
    intro P hP
    have := lagrange_coeff (Finset.univ : Finset (Fin n)) x hinj P (by rwa [hcard])
    rwa [hcard] at this
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have := key (X ^ r) (by rw [degree_X_pow]; exact_mod_cast (by omega : r < n))
    simp only [eval_pow, eval_X] at this
    rw [← this, coeff_X_pow, if_neg (by omega)]
  · have := key (X ^ (n - 1)) (by rw [degree_X_pow]; exact_mod_cast (by omega : n - 1 < n))
    simp only [eval_pow, eval_X] at this
    rw [← this, coeff_X_pow_self]
  · have hmon : (∏ j : Fin n, (X - C (x j))).Monic :=
      monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
    have hdeg : (∏ j : Fin n, (X - C (x j))).natDegree = n := by
      rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
      simp
    have hlt : (X ^ n - ∏ j : Fin n, (X - C (x j)) : K[X]).degree < n := by
      have h1 : (X ^ n : K[X]).degree = ((n : ℕ) : WithBot ℕ) := degree_X_pow n
      have h2 : (∏ j : Fin n, (X - C (x j))).degree = ((n : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hmon.ne_zero, hdeg]
      have := degree_sub_lt_left (p := (X ^ n : K[X])) (q := ∏ j : Fin n, (X - C (x j)))
        (by rw [h1, h2]) (pow_ne_zero n X_ne_zero) (by rw [hmon.leadingCoeff, leadingCoeff_X_pow])
      rwa [h1] at this
    have := key _ hlt
    rw [coeff_sub, coeff_X_pow, if_neg (by omega), zero_sub] at this
    have hc := prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin n)) x (by simp; omega)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    rw [hc, neg_neg] at this
    rw [this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_sub, eval_pow, eval_X, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp),
      sub_zero]

end TAOCP.S1_2_3.Ex33
