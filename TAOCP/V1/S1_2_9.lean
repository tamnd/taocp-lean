/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation
import TAOCP.V1.S1_2_6

/-!
# Section 1.2.9: generating functions

A generating function is a formal power series, `TAOCP.ogf a` in `PowerSeries`. This file states the operations A to E of the section (addition, shifting, multiplication, change of `z`, differentiation and integration), the known series of F, the extraction of coefficients, and the complete homogeneous sums `h_m` of the end of the section with their recurrence (39). Series over `ℚ` carry the logarithm and the harmonic numbers. Equations about the analytic sum for a real `z` are stated for the logarithm, the exponential and the binomial series.

Partial forms: Eq. (9) is stated for a finite product. Eq. (19) is stated as a formal series for a natural exponent, and for a real exponent only as a convergent sum for real `|x| < 1`. Eq. (37) is stated only after differentiation (`derivative_hSeries`), since Mathlib has no logarithm of a general formal series. Eq. (33) is stated with the multiplicities of the indices in place of the nondecreasing index sequences.

Left out: Eqs. (21) and (30) (series defined by an implicit equation), Eq. (32) (the Cauchy contour integral), and the explicit sum (38) over partitions.
-/
open PowerSeries Finset TAOCP

namespace TAOCP.S1_2_9

/-! ### Operations on generating functions -/

section Operations

variable {R : Type*} [CommRing R]

/-- Eq. (1) of Section 1.2.9: the coefficient of `z^n` in the generating function of `a` is `a n`. -/
theorem eq1 (a : ℕ → R) (n : ℕ) : coeff n (ogf a) = a n := coeff_ogf a n

/-- Eq. (2) of Section 1.2.9 (operation A, addition): `α G(z) + β H(z)` generates `α a_n + β b_n`. -/
theorem eq2 (α β : R) (a b : ℕ → R) :
    C α * ogf a + C β * ogf b = ogf (fun n => α * a n + β * b n) := by
  ext n
  simp

/-- Eq. (3) of Section 1.2.9 (operation B, shifting): `z^m G(z)` generates `a_(n-m)`, read as `0` for `n < m`. The subtraction `n - m` is only used when `m ≤ n`. -/
theorem eq3 (m : ℕ) (a : ℕ → R) :
    X ^ m * ogf a = ogf (fun n => if m ≤ n then a (n - m) else 0) := by
  ext n
  rw [coeff_X_pow_mul']
  simp

/-- Eq. (4) of Section 1.2.9: shifting down, multiplied by `z^m` so that no division is needed. `G(z)` is its first `m` terms plus `z^m` times the generating function of `a_(n+m)`. -/
theorem eq4 (m : ℕ) (a : ℕ → R) :
    ogf a = ∑ i ∈ range m, C (a i) * X ^ i + X ^ m * ogf (fun n => a (n + m)) := by
  ext n
  rw [map_add, coeff_X_pow_mul', map_sum]
  simp only [coeff_C_mul, coeff_X_pow, coeff_ogf]
  by_cases h : m ≤ n
  · rw [if_pos h]
    have : ∑ i ∈ range m, a i * (if n = i then (1 : R) else 0) = 0 :=
      sum_eq_zero fun i hi => by
        have := mem_range.1 hi
        rw [if_neg (by omega)]; simp
    rw [this, zero_add]
    congr 1
    omega
  · rw [if_neg h, add_zero]
    rw [sum_eq_single n]
    · simp
    · intro i _ hi
      rw [if_neg (Ne.symm hi)]; simp
    · intro hn
      exact absurd (mem_range.2 (by omega)) hn

/-- Eq. (5) of Section 1.2.9: `1 / (1 - z) = 1 + z + z^2 + ...`. The series of ones times `1 - z` is `1`. -/
theorem eq5 : ogf (fun _ : ℕ => (1 : R)) * (1 - X) = 1 :=
  mk_one_mul_one_sub_eq_one R

/-- Eq. (6) of Section 1.2.9 (operation C, multiplication): the product of two generating functions generates the convolution. -/
theorem eq6 (a b : ℕ → R) :
    ogf a * ogf b = ogf (fun n => ∑ p ∈ antidiagonal n, a p.1 * b p.2) := by
  ext n
  rw [coeff_ogf_mul, coeff_ogf]

/-- Eq. (7) of Section 1.2.9: `G(z) / (1 - z)` generates the partial sums `a_0 + ... + a_n`. -/
theorem eq7 (a : ℕ → R) :
    ogf (fun _ : ℕ => (1 : R)) * ogf a = ogf (fun n => ∑ k ∈ range (n + 1), a k) := by
  rw [mul_comm, eq6]
  ext n
  simp only [coeff_ogf, mul_one]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => a i) n

end Operations

section Operations2

variable {R : Type*} [CommRing R]

/-- Eq. (8) of Section 1.2.9: the product of three generating functions. The coefficient is the sum over the splittings `n = i + j + k` of `a_i b_j c_k`. -/
theorem eq8 (a b c : ℕ → R) (n : ℕ) :
    coeff n (ogf a * ogf b * ogf c) =
      ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.1, a q.1 * b q.2 * c p.2 := by
  rw [coeff_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [coeff_ogf, coeff_ogf_mul, sum_mul]

/-- Eq. (9) of Section 1.2.9, for a finite product: the coefficient of `z^n` in a product of series is the sum, over the ways to split `n` among the factors, of the products of the chosen coefficients. -/
theorem eq9 {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → R⟦X⟧) (n : ℕ) :
    coeff n (∏ j ∈ s, F j) = ∑ l ∈ finsuppAntidiag s n, ∏ j ∈ s, coeff (l j) (F j) :=
  coeff_prod F n s

end Operations2

section Egf

/-- Eq. (11) of Section 1.2.9 (with Eq. (10)): the product of the exponential generating functions of `a` and `b` is the exponential generating function of the binomial convolution `c_n = ∑ C(n, k) a_k b_(n-k)`. The sum runs over the pairs `(k, n - k)`. -/
theorem eq11 (a b : ℕ → ℚ) :
    egf a * egf b = egf (fun n => ∑ p ∈ antidiagonal n, (n.choose p.1 : ℚ) * a p.1 * b p.2) := by
  ext n
  rw [coeff_mul, coeff_egf, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = n := mem_antidiagonal.1 hp
  subst hp'
  simp only [coeff_egf, Algebra.algebraMap_self, RingHom.id_apply]
  have h := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
  have h1 : ((p.1 + p.2).choose p.1 : ℚ) * (p.1.factorial) * (p.2.factorial) =
      (p.1 + p.2).factorial := by
    rw [Nat.choose_symm_add]
    exact_mod_cast h
  rw [← h1]
  have h2 : (p.1.factorial : ℚ) ≠ 0 := by positivity
  have h3 : (p.2.factorial : ℚ) ≠ 0 := by positivity
  have h4 : ((p.1 + p.2).choose p.1 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right _ _)).ne'
  field_simp

end Egf

/-! ### Change of `z` -/

/-- Operation D of Section 1.2.9: `G(c z)` generates `c^n a_n`. -/
theorem opD {R : Type*} [CommRing R] (c : R) (a : ℕ → R) :
    rescale c (ogf a) = ogf (fun n => c ^ n * a n) := by
  ext n
  simp [coeff_rescale]

/-- Eq. (12) of Section 1.2.9, even part: `(G(z) + G(-z)) / 2` keeps the terms of even index. -/
theorem eq12_even (a : ℕ → ℚ) (n : ℕ) :
    coeff n (C (1 / 2 : ℚ) * (ogf a + rescale (-1 : ℚ) (ogf a))) = if Even n then a n else 0 := by
  rw [coeff_C_mul, map_add, coeff_rescale]
  simp only [coeff_ogf]
  rcases Nat.even_or_odd n with h | h
  · simp [h.neg_one_pow, h]; ring
  · simp [h.neg_one_pow, Nat.not_even_iff_odd.2 h]

/-- Eq. (12) of Section 1.2.9, odd part: `(G(z) - G(-z)) / 2` keeps the terms of odd index. -/
theorem eq12_odd (a : ℕ → ℚ) (n : ℕ) :
    coeff n (C (1 / 2 : ℚ) * (ogf a - rescale (-1 : ℚ) (ogf a))) = if Odd n then a n else 0 := by
  rw [coeff_C_mul, map_sub, coeff_rescale]
  simp only [coeff_ogf]
  rcases Nat.even_or_odd n with h | h
  · simp [h.neg_one_pow, Nat.not_odd_iff_even.2 h]
  · simp [h.neg_one_pow, h]; ring

/-- Eq. (13) of Section 1.2.9: the terms `a_n z^n` with `n mod m = r` are extracted by the roots of unity filter with `ω = exp (2 π i / m)`. -/
theorem eq13 (m : ℕ) (hm : m ≠ 0) (a : ℕ → ℂ) (r : ℕ) (hr : r < m) :
    C (1 / (m : ℂ)) * ∑ k ∈ range m,
        C (((Complex.exp (2 * Real.pi * Complex.I / m)) ^ k) ^ r)⁻¹ *
          rescale ((Complex.exp (2 * Real.pi * Complex.I / m)) ^ k) (ogf a) =
      ogf (fun n => if n % m = r then a n else 0) := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / m) with hω
  have hprim : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  ext n
  rw [coeff_C_mul, map_sum, coeff_ogf]
  simp only [coeff_C_mul, coeff_rescale, coeff_ogf]
  set t : ℂ := ω ^ n * (ω ^ r)⁻¹ with ht
  have hk : ∀ k : ℕ, ((ω ^ k) ^ r)⁻¹ * ((ω ^ k) ^ n * a n) = t ^ k * a n := by
    intro k
    have e1 : (ω ^ k) ^ r = (ω ^ r) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    have e2 : (ω ^ k) ^ n = (ω ^ n) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e1, e2, ht, mul_pow, inv_pow]
    ring
  simp only [hk]
  rw [← sum_mul]
  have hn : ω ^ n = ω ^ (n % m) := by
    conv_lhs => rw [← Nat.div_add_mod n m]
    rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
  by_cases h : n % m = r
  · have : t = 1 := by
      rw [ht, hn, h]
      exact mul_inv_cancel₀ (pow_ne_zero _ (hprim.ne_zero hm))
    rw [if_pos h, this]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    field_simp
  · rw [if_neg h]
    have hne : t ≠ 1 := by
      intro h1
      apply h
      have : ω ^ n = ω ^ r := by
        rw [ht] at h1
        have h0 : ω ^ r ≠ 0 := pow_ne_zero _ (hprim.ne_zero hm)
        field_simp at h1
        exact h1
      rw [hn] at this
      exact hprim.pow_inj (Nat.mod_lt _ (Nat.pos_of_ne_zero hm)) hr this
    have htm : t ^ m = 1 := by
      rw [ht, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm n m, mul_comm r m, pow_mul, pow_mul,
        hprim.pow_eq_one]
      simp
    have hs : (∑ k ∈ range m, t ^ k) * (t - 1) = 0 := by
      rw [geom_sum_mul, htm, sub_self]
    rcases mul_eq_zero.1 hs with h' | h'
    · rw [h']; simp
    · exact absurd (sub_eq_zero.1 h') hne

/-! ### Differentiation and integration -/

/-- Eq. (14) of Section 1.2.9: the derivative of `G(z)` generates `(k + 1) a_(k+1)`. -/
theorem eq14 (a : ℕ → ℚ) : d⁄dX (ogf a) = ogf (fun k => (k + 1 : ℚ) * a (k + 1)) := by
  ext n
  rw [coeff_derivative]
  simp [mul_comm]

/-- Eq. (14) of Section 1.2.9, second part: `z G'(z)` generates `n a_n`. -/
theorem eq14_mul_X (a : ℕ → ℚ) : X * d⁄dX (ogf a) = ogf (fun n => (n : ℚ) * a n) := by
  ext n
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul]
    simp [coeff_derivative, mul_comm]

/-- The formal integral of a series over `ℚ`. Its coefficient of `z^k` is `a_(k-1) / k` for `k ≥ 1` and `0` for `k = 0`. The subtraction `k - 1` is used only when `k ≠ 0`. -/
noncomputable def integral (G : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  mk fun k => if k = 0 then 0 else coeff (k - 1) G / k

/-- Eq. (15) of Section 1.2.9: the integral of the generating function of `a` generates `a_(k-1) / k`. -/
theorem eq15 (a : ℕ → ℚ) :
    integral (ogf a) = ogf (fun k => if k = 0 then 0 else a (k - 1) / k) := by
  ext n
  simp [integral]

/-- Eq. (15) of Section 1.2.9, check: differentiating the integral gives back the series. -/
theorem derivative_integral (G : ℚ⟦X⟧) : d⁄dX (integral G) = G := by
  ext n
  rw [coeff_derivative]
  simp only [integral, coeff_mk]
  rw [if_neg (Nat.succ_ne_zero n)]
  have : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp

/-- Eq. (16) of Section 1.2.9: the derivative of Eq. (5), `1 / (1 - z)^2 = ∑ (k + 1) z^k`. The series of the numbers `k + 1` times `(1 - z)^2` is `1`. -/
theorem eq16 : ogf (fun k : ℕ => (k + 1 : ℚ)) * (1 - X) ^ 2 = 1 := by
  have h := (invOneSubPow ℚ 2).val_inv
  have h2 : (invOneSubPow ℚ 2).val = ogf (fun k : ℕ => (k + 1 : ℚ)) := by
    rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos (S := ℚ) (d := 2) (by norm_num)]
    ext n
    simp [ogf, add_comm]
  rw [← h2]
  exact h

/-- Eq. (16) of Section 1.2.9, as the derivative of the series of ones. -/
theorem eq16_derivative : d⁄dX (ogf (fun _ : ℕ => (1 : ℚ))) = ogf (fun k : ℕ => (k + 1 : ℚ)) := by
  rw [eq14]; simp

/-- The series `ln (1 / (1 - z))` of Eq. (17), as the negative of the logarithm series of Mathlib composed with `z ↦ -z`. -/
noncomputable def lnInvOneSub : ℚ⟦X⟧ := -(rescale (-1 : ℚ) (log ℚ))

/-- Eq. (17) of Section 1.2.9: `ln (1 / (1 - z)) = ∑ z^k / k` for `k ≥ 1`. -/
theorem eq17 (k : ℕ) : coeff k lnInvOneSub = if k = 0 then 0 else 1 / (k : ℚ) := by
  rw [lnInvOneSub, map_neg, coeff_rescale, coeff_log]
  rcases k with _ | k
  · simp
  · simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.succ_ne_zero, if_false]
    have e : (-1 : ℚ) ^ (k + 1) * (-1) ^ (k + 1 + 1) = -1 := by
      rw [← pow_add, show k + 1 + (k + 1 + 1) = 2 * (k + 1) + 1 by ring, pow_succ, pow_mul]
      simp
    rw [← mul_div_assoc, e]
    ring

/-- Eq. (17) of Section 1.2.9, analytic form: for real `x` with `|x| < 1`, `∑ x^(k+1) / (k+1)` is `-ln (1 - x)`. -/
theorem eq17_real {x : ℝ} (h : |x| < 1) :
    HasSum (fun k : ℕ => x ^ (k + 1) / (k + 1)) (-Real.log (1 - x)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one h

/-- Eq. (18) of Section 1.2.9: `(1 / (1 - z)) ln (1 / (1 - z))` generates the harmonic numbers. -/
theorem eq18 :
    ogf (fun _ : ℕ => (1 : ℚ)) * lnInvOneSub = ogf (fun k => (harmonic k : ℚ)) := by
  ext n
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_ogf, mul_one, eq17]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, harmonic_succ]
    simp

/-! ### Known generating functions -/

/-- Eq. (19) of Section 1.2.9 for a natural exponent: `(1 + z)^r = ∑ C(r, k) z^k`. -/
theorem eq19 (r : ℕ) : (1 + X : ℚ⟦X⟧) ^ r = ogf (fun k => (r.choose k : ℚ)) := by
  ext n
  have h : (1 + X : ℚ⟦X⟧) ^ r = (((1 : Polynomial ℚ) + Polynomial.X) ^ r).toPowerSeries := by simp
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  simp

/-- Eq. (19) of Section 1.2.9 for a real exponent `r`, as a convergent sum: for real `x` with `|x| < 1`, the sum of `C(r, k) x^k` is `(1 + x)^r`. This is Eq. (15) of Section 1.2.6. -/
theorem eq19_real (r x : ℝ) (hx : |x| < 1) :
    HasSum (fun k : ℕ => binom r k * x ^ k) ((1 + x) ^ r) :=
  TAOCP.S1_2_6.eq15_real r x hx

/-- Eq. (20) of Section 1.2.9: `1 / (1 - z)^(n+1) = ∑ C(n + k, n) z^k`. The series of the numbers `C(n + k, n)` times `(1 - z)^(n+1)` is `1`. -/
theorem eq20 (n : ℕ) :
    ogf (fun k => ((n + k).choose n : ℚ)) * (1 - X) ^ (n + 1) = 1 := by
  have h := (invOneSubPow ℚ (n + 1)).val_inv
  rw [invOneSubPow_val_succ_eq_mk_add_choose] at h
  exact h

/-- Eq. (22) of Section 1.2.9: `e^z = ∑ z^k / k!`, as a formal series. -/
theorem eq22 : exp ℚ = ogf (fun k => 1 / (k.factorial : ℚ)) := by
  ext n
  simp [coeff_exp]

/-- Eq. (22) of Section 1.2.9, analytic form: `∑ x^k / k!` converges to `e^x` for every real `x`. -/
theorem eq22_real (x : ℝ) : HasSum (fun k : ℕ => x ^ k / k.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- Eq. (24) of Section 1.2.9: `ln (1 + z) = ∑ (-1)^(k+1) z^k / k`, as a formal series. -/
theorem eq24 (k : ℕ) :
    coeff k (log ℚ) = if k = 0 then 0 else (-1 : ℚ) ^ (k + 1) / k := by
  simp

/-- Eq. (24) of Section 1.2.9, analytic form: for real `x` with `|x| < 1`, the sum of `(-1)^k x^(k+1) / (k+1)` is `ln (1 + x)`. -/
theorem eq24_real {x : ℝ} (h : |x| < 1) :
    HasSum (fun k : ℕ => (-1) ^ k * x ^ (k + 1) / (k + 1)) (Real.log (1 + x)) := by
  have h1 := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by rwa [abs_neg])).neg
  rw [sub_neg_eq_add, neg_neg] at h1
  convert h1 using 1
  funext k
  rw [neg_pow x (k + 1), pow_succ (-1 : ℝ) k]
  ring

/-- Eq. (25) of Section 1.2.9: `ln (1 / (1 - z)) / (1 - z)^(m+1)` generates `(H_(m+k) - H_m) C(m + k, k)`. The factor `1 / (1 - z)^(m+1)` is the series of the numbers `C(m + k, m)`, by Eq. (20). The term for `k = 0` is zero, as in the book. -/
theorem eq25 (m : ℕ) :
    ogf (fun k => ((m + k).choose m : ℚ)) * lnInvOneSub =
      ogf (fun k => (harmonic (m + k) - harmonic m) * ((m + k).choose k : ℚ)) := by
  induction m with
  | zero =>
    simp only [zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, harmonic_zero,
      sub_zero, mul_one]
    exact eq18
  | succ m ih =>
    have hs : ogf (fun k => ((m + 1 + k).choose (m + 1) : ℚ)) =
        ogf (fun _ : ℕ => (1 : ℚ)) * ogf (fun k => ((m + k).choose m : ℚ)) := by
      rw [eq7]
      congr 1
      funext k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [sum_range_succ, ← ihk]
        have h : (m + 1 + (k + 1)).choose (m + 1) =
            (m + 1 + k).choose (m + 1) + (m + (k + 1)).choose m := by
          rw [show m + 1 + (k + 1) = (m + k + 1) + 1 by ring, Nat.choose_succ_succ,
            show m + 1 + k = m + k + 1 by ring, show m + (k + 1) = m + k + 1 by ring]
          ring
        exact_mod_cast h
    rw [hs, mul_assoc, ih, eq7]
    congr 1
    funext k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [sum_range_succ, ihk]
      rw [show m + 1 + k = m + k + 1 by ring, show m + (k + 1) = m + k + 1 by ring,
        show m + 1 + (k + 1) = m + k + 1 + 1 by ring, Nat.choose_succ_succ (m + k + 1) k,
        harmonic_succ (m + k + 1), harmonic_succ m]
      have rel : ((m + k + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) =
          ((m + k + 1).choose k : ℚ) * ((m : ℚ) + 1) := by
        have h := Nat.choose_succ_right_eq (m + k + 1) k
        rw [show m + k + 1 - k = m + 1 by omega] at h
        exact_mod_cast h
      have hm : (m : ℚ) + 1 ≠ 0 := by positivity
      have hc0 : ((m + k + 1).choose k : ℚ) =
          ((m + k + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) / ((m : ℚ) + 1) := by
        rw [eq_div_iff hm, rel]
      push_cast
      rw [hc0]
      have hmk : (m : ℚ) + k + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring

/-- Eq. (29) of Section 1.2.9: `z / (e^z - 1) = ∑ B_k z^k / k!`. Stated as: the series of `B_k / k!` times `e^z - 1` is `z`. -/
theorem eq29 : egf (fun k => (bernoulli k : ℚ)) * (exp ℚ - 1) = X := by
  have h := bernoulliPowerSeries_mul_exp_sub_one ℚ
  rw [← h]
  congr 1
  ext n
  simp [bernoulliPowerSeries, egf, div_eq_mul_inv, mul_comm]

/-- Eq. (31) of Section 1.2.9: `[z^n] G(z) / (1 - z)` is the partial sum `a_0 + ... + a_n`. -/
theorem eq31 (a : ℕ → ℚ) (n : ℕ) :
    coeff n (ogf (fun _ : ℕ => (1 : ℚ)) * ogf a) = ∑ k ∈ range (n + 1), a k := by
  rw [eq7, coeff_ogf]

/-! ### Stirling numbers in generating functions -/

/-- The derivative of `e^z - 1` is `e^z`, which is `(e^z - 1) + 1`. -/
theorem derivative_exp_sub_one : d⁄dX (exp ℚ - 1) = (exp ℚ - 1) + 1 := by
  rw [map_sub, derivative_exp, derivative_one, sub_zero]
  ring

/-- Eq. (23) of Section 1.2.9, coefficient form: the coefficient of `z^k` in `(e^z - 1)^n` is `n! {k n} / k!`. -/
theorem coeff_exp_sub_one_pow (k : ℕ) :
    ∀ n : ℕ, coeff k ((exp ℚ - 1) ^ n) = (n.factorial : ℚ) * stirling2 k n / k.factorial := by
  induction k with
  | zero =>
    intro n
    cases n with
    | zero => simp [stirling2]
    | succ n =>
      rw [coeff_zero_eq_constantCoeff_apply, map_pow]
      simp [stirling2]
  | succ k ih =>
    intro n
    cases n with
    | zero => simp [stirling2]
    | succ n =>
      have hd : d⁄dX ((exp ℚ - 1) ^ (n + 1)) =
          C ((n + 1 : ℚ)) * ((exp ℚ - 1) ^ (n + 1) + (exp ℚ - 1) ^ n) := by
        rw [derivative_pow, derivative_exp_sub_one]
        simp only [Nat.add_sub_cancel, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
        ring
      have h := congrArg (coeff k) hd
      rw [coeff_derivative, coeff_C_mul, map_add, ih (n + 1), ih n] at h
      rw [stirling2_succ_succ]
      have hk : (k.factorial : ℚ) ≠ 0 := by positivity
      have hk1 : ((k + 1).factorial : ℚ) ≠ 0 := by positivity
      rw [eq_div_iff hk1]
      rw [Nat.factorial_succ, Nat.factorial_succ] at *
      push_cast at *
      field_simp at h
      field_simp
      nlinarith [h]

/-- Eq. (23) of Section 1.2.9: `(e^z - 1)^n = n! ∑ {k n} z^k / k!`, with the Stirling numbers of the second kind. -/
theorem eq23 (n : ℕ) :
    (exp ℚ - 1) ^ n = ogf (fun k => (n.factorial : ℚ) * stirling2 k n / k.factorial) := by
  ext k
  rw [coeff_exp_sub_one_pow, coeff_ogf]

/-- The derivative of `ln (1 / (1 - z))` is the series of ones, that is `1 / (1 - z)`. -/
theorem derivative_lnInvOneSub : d⁄dX lnInvOneSub = ogf (fun _ : ℕ => (1 : ℚ)) := by
  ext n
  rw [coeff_derivative, eq17]
  simp only [Nat.succ_ne_zero, if_false, coeff_ogf]
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The coefficient of `(1 - z) P'(z)` is `(k + 1) p_(k+1) - k p_k`. -/
theorem coeff_one_sub_X_mul_derivative (P : ℚ⟦X⟧) (k : ℕ) :
    coeff k ((1 - X) * d⁄dX P) = (k + 1) * coeff (k + 1) P - k * coeff k P := by
  rw [sub_mul, one_mul, map_sub, coeff_derivative]
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- Eq. (26) of Section 1.2.9, coefficient form: the coefficient of `z^k` in `(ln (1 / (1 - z)))^n` is `n! [k n] / k!`. -/
theorem coeff_lnInvOneSub_pow (k : ℕ) :
    ∀ n : ℕ, coeff k (lnInvOneSub ^ n) = (n.factorial : ℚ) * stirling1 k n / k.factorial := by
  induction k with
  | zero =>
    intro n
    cases n with
    | zero => simp [stirling1, Nat.stirlingFirst]
    | succ n =>
      rw [coeff_zero_eq_constantCoeff_apply, map_pow]
      have : constantCoeff lnInvOneSub = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, eq17]; simp
      simp [this, stirling1, Nat.stirlingFirst]
  | succ k ih =>
    intro n
    cases n with
    | zero => simp [stirling1, Nat.stirlingFirst]
    | succ n =>
      have hd : (1 - X) * d⁄dX (lnInvOneSub ^ (n + 1)) = C ((n + 1 : ℚ)) * lnInvOneSub ^ n := by
        rw [derivative_pow, derivative_lnInvOneSub]
        have h5 := eq5 (R := ℚ)
        simp only [Nat.add_sub_cancel, map_add, map_natCast, map_one, Nat.cast_add,
          Nat.cast_one]
        linear_combination ((n + 1 : ℚ⟦X⟧) * lnInvOneSub ^ n) * h5
      have h := congrArg (coeff k) hd
      rw [coeff_one_sub_X_mul_derivative, coeff_C_mul, ih (n + 1), ih n] at h
      rw [stirling1_succ_succ]
      have hk : (k.factorial : ℚ) ≠ 0 := by positivity
      have hk1 : ((k + 1).factorial : ℚ) ≠ 0 := by positivity
      rw [eq_div_iff hk1]
      rw [Nat.factorial_succ, Nat.factorial_succ] at *
      push_cast at *
      field_simp at h
      field_simp
      nlinarith [h]

/-- Eq. (26) of Section 1.2.9: `(ln (1 / (1 - z)))^n = n! ∑ [k n] z^k / k!`, with the Stirling numbers of the first kind. -/
theorem eq26 (n : ℕ) :
    lnInvOneSub ^ n = ogf (fun k => (n.factorial : ℚ) * stirling1 k n / k.factorial) := by
  ext k
  rw [coeff_lnInvOneSub_pow, coeff_ogf]

/-- Eq. (27) of Section 1.2.9: `z (z + 1) ... (z + n - 1) = ∑ [n k] z^k`, with the Stirling numbers of the first kind. -/
theorem eq27 {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    ∏ i ∈ range n, (x + i) = ∑ k ∈ range (n + 1), (stirling1 n k : R) * x ^ k := by
  induction n with
  | zero => simp [stirling1, Nat.stirlingFirst]
  | succ n ih =>
    rw [prod_range_succ, ih, sum_range_succ' _ (n + 1)]
    have h0 : (stirling1 (n + 1) 0 : R) = 0 := by simp [stirling1, Nat.stirlingFirst]
    have hz : (stirling1 n (n + 1) : R) = 0 := by
      have := Nat.stirlingFirst_eq_zero_of_lt (n := n) (k := n + 1) (by omega)
      simp [stirling1, this]
    have hA : ∑ k ∈ range (n + 1), (stirling1 n k : R) * x ^ k =
        ∑ k ∈ range n, (stirling1 n (k + 1) : R) * x ^ (k + 1) + stirling1 n 0 := by
      rw [sum_range_succ']; simp
    have hB : ∑ k ∈ range (n + 1), (stirling1 n (k + 1) : R) * x ^ (k + 1) =
        ∑ k ∈ range n, (stirling1 n (k + 1) : R) * x ^ (k + 1) := by
      rw [sum_range_succ, hz]; simp
    have hn0 : (n : R) * stirling1 n 0 = 0 := by
      cases n <;> simp [stirling1, Nat.stirlingFirst]
    have e : ∀ k : ℕ, (stirling1 (n + 1) (k + 1) : R) * x ^ (k + 1) =
        n * ((stirling1 n (k + 1) : R) * x ^ (k + 1)) + x * ((stirling1 n k : R) * x ^ k) := by
      intro k
      rw [stirling1_succ_succ]
      push_cast
      ring
    simp only [e, sum_add_distrib, ← mul_sum]
    have hAB : ∑ k ∈ range (n + 1), (stirling1 n k : R) * x ^ k =
        ∑ k ∈ range (n + 1), (stirling1 n (k + 1) : R) * x ^ (k + 1) + stirling1 n 0 := by
      rw [hA, hB]
    linear_combination (n : R) * hAB + hn0 - x ^ 0 * h0

/-- Eq. (28) of Section 1.2.9: `z^n / ((1 - z)(1 - 2 z) ... (1 - n z)) = ∑ {k n} z^k`. Stated without division: the product `(1 - z) ... (1 - n z)` times the series of the numbers `{k n}` is `z^n`. -/
theorem eq28 (n : ℕ) :
    (∏ i ∈ Icc 1 n, (1 - C (i : ℚ) * X)) * ogf (fun k => (stirling2 k n : ℚ)) = X ^ n := by
  induction n with
  | zero =>
    ext k
    rcases k with _ | k <;> simp [stirling2]
  | succ n ih =>
    have key : (1 - C ((n + 1 : ℕ) : ℚ) * X) * ogf (fun k => (stirling2 k (n + 1) : ℚ)) =
        X * ogf (fun k => (stirling2 k n : ℚ)) := by
      ext k
      rcases k with _ | k
      · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_zero_X_mul, coeff_zero_X_mul,
          coeff_ogf]
        simp [stirling2]
      · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul,
          coeff_ogf, coeff_ogf, coeff_ogf, stirling2_succ_succ]
        push_cast
        ring
    rw [prod_Icc_succ_top (by omega), mul_assoc, key, pow_succ]
    linear_combination X * ih


/-! ### Complete homogeneous sums -/

/-- The series `1 / (1 - c z) = 1 + c z + c^2 z^2 + ...`. -/
noncomputable def geom (c : ℚ) : ℚ⟦X⟧ := mk fun k => c ^ k

/-- `geom c` is the inverse of `1 - c z`. -/
theorem geom_mul (c : ℚ) : geom c * (1 - C c * X) = 1 := by
  have : geom c * (1 - C c * X) = geom c - C c * (X * geom c) := by ring
  rw [this]
  ext n
  rcases n with _ | n
  · simp [geom]
  · rw [map_sub, coeff_C_mul, coeff_succ_X_mul]
    simp [geom, pow_succ]
    ring

/-- The derivative of `1 / (1 - c z)` is `c / (1 - c z)^2`. -/
theorem derivative_geom (c : ℚ) : d⁄dX (geom c) = C c * geom c ^ 2 := by
  have h1 := geom_mul c
  have h2 : (1 - C c * X) * d⁄dX (geom c) = C c * geom c := by
    have h := congrArg (fun f => d⁄dX f) h1
    simp only [Derivation.leibniz, map_sub, derivative_one, smul_eq_mul, derivative_C,
      derivative_X] at h
    simp at h
    linear_combination h
  linear_combination (-(d⁄dX (geom c))) * h1 + geom c * h2

/-- The series `C c * geom c` is the series of `c^(k+1)`. -/
theorem C_mul_geom (c : ℚ) : C c * geom c = mk fun k => c ^ (k + 1) := by
  ext n
  simp [geom, pow_succ, mul_comm]

variable {ι : Type*} (s : Finset ι) (x : ι → ℚ)

/-- Eq. (36) of Section 1.2.9: the generating function `G(z) = ∏ 1 / (1 - x_i z)` of the sums `h_m`. -/
noncomputable def hSeries : ℚ⟦X⟧ := ∏ i ∈ s, geom (x i)

/-- Eq. (35) of Section 1.2.9: `h_m` is the coefficient of `z^m` in `G(z)`. The theorem `eq33` shows that this is the sum (33) of the book. -/
noncomputable def hh (m : ℕ) : ℚ := coeff m (hSeries s x)

/-- Eq. (33) of Section 1.2.9: `h_m` is the sum of the products `x_(j_1) ... x_(j_m)` over the index sequences `j_1 ≤ ... ≤ j_m`. A nondecreasing sequence is given by the number of times `l i` that each index `i` occurs, with `∑ l i = m`, and its product is `∏ x_i^(l i)`; the sum is stated in this form. -/
theorem eq33 [DecidableEq ι] (m : ℕ) :
    hh s x m = ∑ l ∈ finsuppAntidiag s m, ∏ i ∈ s, x i ^ l i := by
  rw [hh, hSeries, coeff_prod]
  simp [geom, coeff_mk]

/-- Eq. (34) of Section 1.2.9: the power sum `S_j = ∑ x_k^j`. -/
def powSum (j : ℕ) : ℚ := ∑ i ∈ s, x i ^ j

/-- Eq. (36) of Section 1.2.9: `G(z)` is the reciprocal of the polynomial `(1 - x_1 z) ... (1 - x_n z)`. -/
theorem eq36 : (∏ i ∈ s, (1 - C (x i) * X)) * hSeries s x = 1 := by
  rw [hSeries, mul_comm, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => geom_mul (x i)

/-- The derivative of `G(z)` is `G(z)` times the series of the power sums `S_(k+1)`. This is Eq. (37) after differentiation. -/
theorem derivative_hSeries :
    d⁄dX (hSeries s x) = hSeries s x * mk fun k => powSum s x (k + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext n; simp [hSeries, powSum]
  | insert a s ha ih =>
    have e : (mk fun k => powSum (insert a s) x (k + 1)) =
        C (x a) * geom (x a) + mk fun k => powSum s x (k + 1) := by
      rw [C_mul_geom]
      ext k
      simp [powSum, sum_insert ha]
    simp only [hSeries] at ih ⊢
    rw [prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, derivative_geom, e]
    ring

/-- Eq. (39) of Section 1.2.9: `(m + 1) h_(m+1) = S_1 h_m + S_2 h_(m-1) + ... + S_(m+1) h_0`. The sum runs over the pairs `(i, j)` with `i + j = m` and has the term `h_i S_(j+1)`. -/
theorem eq39 (m : ℕ) :
    ((m : ℚ) + 1) * hh s x (m + 1) = ∑ p ∈ antidiagonal m, hh s x p.1 * powSum s x (p.2 + 1) := by
  have h := congrArg (coeff m) (derivative_hSeries s x)
  rw [coeff_derivative, coeff_mul] at h
  simp only [coeff_mk] at h
  simp only [hh]
  rw [← h]
  ring

/-- The sum `h_0` is `1`. -/
theorem hh_zero : hh s x 0 = 1 := by
  simp [hh, hSeries, geom, coeff_zero_eq_constantCoeff_apply]

/-- Section 1.2.9, after Eq. (34): `h_1 = S_1`. -/
theorem hh_one : hh s x 1 = powSum s x 1 := by
  have := eq39 s x 0
  simp [hh_zero] at this
  simpa using this

/-- Section 1.2.9, after Eq. (34): `h_2 = S_1^2 / 2 + S_2 / 2`. -/
theorem hh_two : hh s x 2 = powSum s x 1 ^ 2 / 2 + powSum s x 2 / 2 := by
  have := eq39 s x 1
  rw [Finset.Nat.antidiagonal_succ] at this
  simp [hh_zero, hh_one] at this
  linarith

/-- Section 1.2.9, after Eq. (34): `h_3 = S_1^3 / 6 + S_1 S_2 / 2 + S_3 / 3`. -/
theorem hh_three :
    hh s x 3 = powSum s x 1 ^ 3 / 6 + powSum s x 1 * powSum s x 2 / 2 + powSum s x 3 / 3 := by
  have := eq39 s x 2
  simp [Finset.Nat.sum_antidiagonal_succ, hh_zero, hh_one, hh_two] at this
  linarith

end TAOCP.S1_2_9
