/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Helpers for the solutions of Section 1.2.9

A sequence `a` with `a_0 = 1` and `(m + 1) a_(m+1) = ∑_(i + j = m) a_i c_(j+1)` has the generating function `exp(∑ c_j z^j / j)`. Its terms are sums over the partitions of `m`, as in Eq. (38). The proof compares `a` with the coefficients of the finite products of the series `exp(c_j z^j / j)`, and uses the generating function of the partitions in Mathlib for the limit of these products.
-/

open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

namespace TAOCP.S1_2_9

/-- The series `exp(c z^(J+1) / (J + 1))`. -/
noncomputable def expTerm (c : ℚ) (J : ℕ) : ℚ⟦X⟧ :=
  mk fun n => if (J + 1) ∣ n then (c / (J + 1)) ^ (n / (J + 1)) / ((n / (J + 1)).factorial : ℚ)
    else 0

theorem coeff_zero_expTerm (c : ℚ) (J : ℕ) : coeff 0 (expTerm c J) = 1 := by
  simp [expTerm]

/-- The derivative of `exp(c z^(J+1) / (J + 1))` is `c z^J` times the series. -/
theorem derivative_expTerm (c : ℚ) (J : ℕ) :
    d⁄dX (expTerm c J) = C c * X ^ J * expTerm c J := by
  ext n
  rw [coeff_derivative, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp only [expTerm, coeff_mk]
  by_cases hd : (J + 1) ∣ (n + 1)
  · obtain ⟨k, hk⟩ := hd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
      rcases k with _ | k
      · simp at hk
      · simp⟩
    have hJ : J ≤ n := by nlinarith
    have h1 : (n + 1) / (J + 1) = k + 1 := by rw [hk, Nat.mul_div_cancel_left _ (by omega)]
    have h2 : n - J = (J + 1) * k := by
      have : n + 1 = (J + 1) * k + (J + 1) := by rw [hk]; ring
      omega
    have h3 : (n - J) / (J + 1) = k := by rw [h2, Nat.mul_div_cancel_left _ (by omega)]
    rw [if_pos ⟨k + 1, hk⟩, if_pos hJ, if_pos ⟨k, h2⟩, h1, h3]
    have hn : ((n : ℚ) + 1) = ((J : ℚ) + 1) * ((k : ℚ) + 1) := by exact_mod_cast hk
    rw [hn, Nat.factorial_succ, div_pow, div_pow, pow_succ c k, pow_succ ((J : ℚ) + 1) k]
    push_cast
    have : (J : ℚ) + 1 ≠ 0 := by positivity
    have : (k.factorial : ℚ) ≠ 0 := by positivity
    have : (k : ℚ) + 1 ≠ 0 := by positivity
    have : ((J : ℚ) + 1) ^ k ≠ 0 := by positivity
    field_simp
  · rw [if_neg hd, zero_mul]
    split_ifs with hJ h2
    · exfalso
      apply hd
      have : n + 1 = (n - J) + (J + 1) := by omega
      rw [this]
      exact Nat.dvd_add h2 dvd_rfl
    · simp
    · simp

/-- The finite product of the series `exp(c_j z^j / j)` for `1 ≤ j ≤ N`. -/
noncomputable def expProd (c : ℕ → ℚ) (N : ℕ) : ℚ⟦X⟧ :=
  ∏ i ∈ range N, expTerm (c (i + 1)) i

/-- The polynomial `c_1 + c_2 z + ... + c_N z^(N-1)`. -/
noncomputable def cPoly (c : ℕ → ℚ) (N : ℕ) : ℚ⟦X⟧ :=
  ∑ i ∈ range N, C (c (i + 1)) * X ^ i

theorem derivative_expProd (c : ℕ → ℚ) (N : ℕ) :
    d⁄dX (expProd c N) = expProd c N * cPoly c N := by
  induction N with
  | zero => simp [expProd, cPoly]
  | succ N ih =>
    simp only [expProd, cPoly] at ih ⊢
    rw [prod_range_succ, sum_range_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      derivative_expTerm]
    ring

theorem coeff_cPoly (c : ℕ → ℚ) (N a : ℕ) :
    coeff a (cPoly c N) = if a < N then c (a + 1) else 0 := by
  simp only [cPoly, map_sum, coeff_C_mul, coeff_X_pow]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq (range N) a]
  simp

theorem coeff_zero_expProd (c : ℕ → ℚ) (N : ℕ) : coeff 0 (expProd c N) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, expProd, map_prod]
  exact prod_eq_one fun i _ => by rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_expTerm]

/-- The coefficients of the finite product agree with `a` up to `z^N`. -/
theorem coeff_expProd (c a : ℕ → ℚ) (h0 : a 0 = 1)
    (hrec : ∀ m : ℕ, ((m : ℚ) + 1) * a (m + 1) = ∑ p ∈ antidiagonal m, a p.1 * c (p.2 + 1))
    (N : ℕ) : ∀ m, m ≤ N → coeff m (expProd c N) = a m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases m with _ | m
    · rw [coeff_zero_expProd, h0]
    · have hd := congrArg (coeff m) (derivative_expProd c N)
      rw [coeff_derivative, coeff_mul] at hd
      have hs : ∑ p ∈ antidiagonal m, coeff p.1 (expProd c N) * coeff p.2 (cPoly c N) =
          ∑ p ∈ antidiagonal m, a p.1 * c (p.2 + 1) := by
        refine sum_congr rfl fun p hp => ?_
        have hp' := mem_antidiagonal.mp hp
        rw [coeff_cPoly, if_pos (by omega), ih p.1 (by omega) (by omega)]
      rw [hs, ← hrec m] at hd
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact mul_left_cancel₀ hm1 (by rw [mul_comm]; exact_mod_cast hd)

/-- The weight `(c_j / j)^k / k!` of `k` parts equal to `j`. -/
noncomputable def wt (c : ℕ → ℚ) (j k : ℕ) : ℚ := (c j / j) ^ k / (k.factorial : ℚ)

/-- The term of Mathlib's partition product for the weight `wt c` is `expTerm`. -/
theorem genFun_term_eq (c : ℕ → ℚ) (J : ℕ) :
    (1 : ℚ⟦X⟧) + ∑' i : ℕ, wt c (J + 1) (i + 1) • (X : ℚ⟦X⟧) ^ ((J + 1) * (i + 1)) =
      expTerm (c (J + 1)) J := by
  ext n
  rw [map_add, (Nat.Partition.summable_genFun_term (wt c) J).map_tsum _
    (WithPiTopology.continuous_coeff ℚ n)]
  simp only [map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero, coeff_one, expTerm,
    coeff_mk, wt]
  by_cases hd : (J + 1) ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by omega)]
    rcases k with _ | k
    · simp
    · rw [if_neg (by positivity), zero_add, tsum_eq_single k]
      · simp
      · intro b hb
        rw [if_neg]
        intro h
        exact hb (by
          have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < J + 1) h
          omega)
  · rw [if_neg hd, if_neg (by rintro rfl; exact hd (dvd_zero _)), zero_add]
    have : ∀ i : ℕ, n ≠ (J + 1) * (i + 1) := fun i h => hd ⟨i + 1, h⟩
    simp [this]

/-- A sequence with `a_0 = 1` and `(m + 1) a_(m+1) = ∑_(i + j = m) a_i c_(j+1)` is given by the sum over the partitions of `m` of the products of `c_j^(k_j) / (j^(k_j) k_j!)`, where `k_j` is the number of parts equal to `j`. -/
theorem partition_formula (c a : ℕ → ℚ) (h0 : a 0 = 1)
    (hrec : ∀ m : ℕ, ((m : ℚ) + 1) * a (m + 1) = ∑ p ∈ antidiagonal m, a p.1 * c (p.2 + 1))
    (m : ℕ) :
    a m = ∑ p : Nat.Partition m, ∏ j ∈ p.parts.toFinset,
      c j ^ p.parts.count j / ((j : ℚ) ^ p.parts.count j * (p.parts.count j).factorial) := by
  have hP := Nat.Partition.hasProd_genFun (R := ℚ) (wt c)
  have hfun : (fun i : ℕ => (1 : ℚ⟦X⟧) + ∑' j : ℕ, wt c (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))) =
      fun i => expTerm (c (i + 1)) i := funext fun i => genFun_term_eq c i
  rw [hfun] at hP
  have ht := ((WithPiTopology.continuous_coeff ℚ m).tendsto _).comp hP.tendsto_prod_nat
  have hev : (coeff m ∘ fun N => ∏ i ∈ range N, expTerm (c (i + 1)) i) =ᶠ[Filter.atTop]
      fun _ => a m :=
    Filter.eventually_atTop.mpr ⟨m, fun N hN => coeff_expProd c a h0 hrec N m hN⟩
  have hlim : coeff m (Nat.Partition.genFun (wt c)) = a m :=
    tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds
  rw [← hlim, Nat.Partition.coeff_genFun]
  refine sum_congr rfl fun p _ => ?_
  simp_rw [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
  refine prod_congr rfl fun j _ => ?_
  simp only [wt, div_pow, div_div]

end TAOCP.S1_2_9
