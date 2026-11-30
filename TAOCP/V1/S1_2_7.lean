/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
import TAOCP.Notation.Harmonic

/-!
# Section 1.2.7: Harmonic numbers

`H_n` is `harmonic n` of Mathlib, a rational number. `H_n^(r)` is `TAOCP.harmonicPow r n`. This file states the numbered equations of the section about these two objects. The asymptotic Eq. (3) is stated in the weak forms that Mathlib supports: the limit with Euler's constant and one-sided bounds.
-/

open Finset

namespace TAOCP.S1_2_7

/-- Eq. (1) of Section 1.2.7: `H_n` is the sum of `1 / k` for `k` from `1` to `n`. -/
theorem eq1 (n : ℕ) : harmonic n = ∑ k ∈ Icc 1 n, (1 / (k : ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [harmonic_succ, ih, sum_Icc_succ_top (by omega)]; push_cast; simp

/-- Eq. (2) of Section 1.2.7: `H_(2^m) ≥ 1 + m / 2`. -/
theorem eq2 (m : ℕ) : 1 + (m : ℚ) / 2 ≤ harmonic (2 ^ m) := by
  induction m with
  | zero => norm_num [harmonic]
  | succ m ih =>
    have h : harmonic (2 ^ (m + 1)) =
        harmonic (2 ^ m) + ∑ i ∈ range (2 ^ m), ((2 ^ m + i + 1 : ℕ) : ℚ)⁻¹ := by
      rw [pow_succ, mul_two, harmonic, harmonic, sum_range_add]
    have hs : (1 / 2 : ℚ) ≤ ∑ i ∈ range (2 ^ m), ((2 ^ m + i + 1 : ℕ) : ℚ)⁻¹ := by
      have : ∑ i ∈ range (2 ^ m), (1 / 2 ^ (m + 1) : ℚ) ≤
          ∑ i ∈ range (2 ^ m), ((2 ^ m + i + 1 : ℕ) : ℚ)⁻¹ := by
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.1 hi
        rw [one_div]
        apply inv_anti₀ (by positivity)
        have : 2 ^ m + i + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
        exact_mod_cast this
      refine le_trans (le_of_eq ?_) this
      simp only [sum_const, card_range, nsmul_eq_mul]
      push_cast
      rw [pow_succ]
      field_simp
    rw [h]
    push_cast at hs ⊢
    linarith

/-- Eq. (3) of Section 1.2.7, in a weak limit form: `H_n - ln n` tends to Euler's constant `γ`. The terms `1/(2n) - 1/(12n^2) + 1/(120n^4)` and the error bound of the book are not stated. -/
theorem eq3_tendsto :
    Filter.Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) Filter.atTop
      (nhds Real.eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log

/-- A weak one-sided consequence of Eq. (3) of Section 1.2.7: `H_n > ln n + γ` for `n ≥ 1`. -/
theorem eq3_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log n + Real.eulerMascheroniConstant < (harmonic n : ℝ) := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hn' : n ≠ 0 := by omega
  simp only [Real.eulerMascheroniSeq', hn', ite_false] at h
  linarith

/-- A weak one-sided consequence of Eq. (3) of Section 1.2.7: `H_n < ln (n + 1) + γ` for every `n`. -/
theorem eq3_upper (n : ℕ) :
    (harmonic n : ℝ) < Real.log (n + 1) + Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  simp only [Real.eulerMascheroniSeq] at h
  linarith

/-- Eq. (4) of Section 1.2.7: the sum of `1 / k^r` for `k` from `1` to `n` is `harmonicPow r n`. -/
theorem eq4 (r n : ℕ) : harmonicPow r n = ∑ k ∈ Icc 1 n, ((k : ℚ) ^ r)⁻¹ := by
  induction n with
  | zero => simp [harmonicPow]
  | succ n ih =>
    rw [harmonicPow_succ, ih, sum_Icc_succ_top (by omega)]
    push_cast; rfl

/-- Section 1.2.7, after Eq. (4): the sums `H_n^(r)` are bounded, here by `2`. The book says this for every real `r > 1`; this statement covers the natural numbers `r ≥ 2`. -/
theorem harmonicPow_lt_two (r n : ℕ) (hr : 2 ≤ r) : harmonicPow r n < 2 := by
  have h2 : ∀ n : ℕ, harmonicPow 2 (n + 1) ≤ 2 - 1 / ((n : ℚ) + 1) := by
    intro n
    induction n with
    | zero => norm_num [harmonicPow]
    | succ n ih =>
      rw [harmonicPow_succ]
      have hn : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      have : (((n + 1 : ℕ) : ℚ) + 1) = (n : ℚ) + 2 := by push_cast; ring
      push_cast at ih ⊢
      have key : ((((n : ℚ) + 1 + 1) ^ 2)⁻¹) ≤ 1 / ((n : ℚ) + 1) - 1 / ((n : ℚ) + 1 + 1) := by
        have e : 1 / ((n : ℚ) + 1) - 1 / ((n : ℚ) + 1 + 1) =
            1 / (((n : ℚ) + 1) * ((n : ℚ) + 1 + 1)) := by
          field_simp; ring
        rw [e, inv_eq_one_div]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      linarith
  have hle : harmonicPow r n ≤ harmonicPow 2 n := by
    unfold harmonicPow
    apply sum_le_sum
    intro i _
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg i : (0 : ℚ) ≤ i)]) hr
  rcases n with _ | n
  · simp [harmonicPow]
  · have := h2 n
    have : (0 : ℚ) < 1 / ((n : ℚ) + 1) := by positivity
    linarith

open Filter Topology in
/-- Eq. (5) of Section 1.2.7: for a natural number `r ≥ 2` the sums `H_n^(r)` tend to the sum of the series `∑ 1 / k^r`. The term for `k = 0` of the series is `1 / 0 = 0` in Lean. -/
theorem eq5 (r : ℕ) (hr : 2 ≤ r) :
    Tendsto (fun n => (harmonicPow r n : ℝ)) atTop (𝓝 (∑' k : ℕ, 1 / (k : ℝ) ^ r)) := by
  have hs : Summable (fun k : ℕ => 1 / (k : ℝ) ^ r) :=
    Real.summable_one_div_nat_pow.2 (by omega)
  have ht := hs.hasSum.tendsto_sum_nat
  rw [← tendsto_add_atTop_iff_nat 1] at ht
  refine ht.congr (fun n => ?_)
  rw [sum_range_succ']
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ r = 0 := by
    simp [show r ≠ 0 by omega]
  rw [h0, add_zero]
  unfold harmonicPow
  push_cast
  simp

/-- Eq. (5) of Section 1.2.7: the value of the series is Riemann's zeta function at `r`. -/
theorem eq5_zeta (r : ℕ) (hr : 2 ≤ r) :
    riemannZeta r = ((∑' k : ℕ, 1 / (k : ℝ) ^ r : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one (by omega)]
  push_cast
  rfl

/-- Eq. (6) of Section 1.2.7: for `j ≥ 1`, the sum of `1 / k^(2j)` is `|B_(2j)| (2π)^(2j) / (2 (2j)!)`. -/
theorem eq6 (j : ℕ) (hj : j ≠ 0) :
    ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * j) =
      (1 / 2) * |(bernoulli (2 * j) : ℝ)| * (2 * Real.pi) ^ (2 * j) / (2 * j).factorial := by
  have h := (hasSum_zeta_nat hj).tsum_eq
  have hpos : 0 < ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * j) := by
    have hs : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (2 * j)) :=
      Real.summable_one_div_nat_pow.2 (by omega)
    refine hs.tsum_pos (fun k => by positivity) 1 ?_
    norm_num
  have hP : 0 < (2 : ℝ) ^ (2 * j - 1) * Real.pi ^ (2 * j) / (2 * j).factorial := by positivity
  have key : ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * j) = (-1) ^ (j + 1) * (bernoulli (2 * j) : ℝ) *
      ((2 : ℝ) ^ (2 * j - 1) * Real.pi ^ (2 * j) / (2 * j).factorial) := by
    rw [h]; ring
  have h2 : (2 : ℝ) ^ (2 * j) = 2 * 2 ^ (2 * j - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hfin : (1 / 2 : ℝ) * (2 * Real.pi) ^ (2 * j) / (2 * j).factorial =
      (2 : ℝ) ^ (2 * j - 1) * Real.pi ^ (2 * j) / (2 * j).factorial := by
    rw [mul_pow, h2]; ring
  rw [key] at hpos ⊢
  rcases neg_one_pow_eq_or ℝ (j + 1) with h1 | h1
  · rw [h1] at hpos ⊢
    have hB : 0 < (bernoulli (2 * j) : ℝ) :=
      (mul_pos_iff_of_pos_right hP).1 (by simpa using hpos)
    rw [abs_of_pos hB, ← hfin]
    ring
  · rw [h1] at hpos ⊢
    have hB : (bernoulli (2 * j) : ℝ) < 0 := by
      have := (mul_pos_iff_of_pos_right hP).1 hpos
      linarith
    rw [abs_of_neg hB, ← hfin]
    ring

/-- The Bernoulli number `B_6 = 1/42`, in Mathlib's convention `bernoulli'`. -/
theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  have c1 : Nat.choose 6 1 = 6 := by decide
  have c2 : Nat.choose 6 2 = 15 := by decide
  have c3 : Nat.choose 6 3 = 20 := by decide
  have c4 : Nat.choose 6 4 = 15 := by decide
  have c5 : Nat.choose 6 5 = 6 := by decide
  rw [bernoulli'_def]
  norm_num [sum_range_succ, h5, c1, c2, c3, c4, c5]

/-- The Bernoulli number `B_8 = -1/30`, in Mathlib's convention `bernoulli'`. -/
theorem bernoulli'_eight : bernoulli' 8 = -1 / 30 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  have h7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  have c1 : Nat.choose 8 1 = 8 := by decide
  have c2 : Nat.choose 8 2 = 28 := by decide
  have c3 : Nat.choose 8 3 = 56 := by decide
  have c4 : Nat.choose 8 4 = 70 := by decide
  have c5 : Nat.choose 8 5 = 56 := by decide
  have c6 : Nat.choose 8 6 = 28 := by decide
  have c7 : Nat.choose 8 7 = 8 := by decide
  rw [bernoulli'_def]
  norm_num [sum_range_succ, h5, h7, bernoulli'_six, c1, c2, c3, c4, c5, c6, c7]

/-- Eq. (7) of Section 1.2.7: the values `ζ(2) = π^2/6`, `ζ(4) = π^4/90`, `ζ(6) = π^6/945` and `ζ(8) = π^8/9450`. -/
theorem eq7 :
    (∑' k : ℕ, 1 / (k : ℝ) ^ 2 = Real.pi ^ 2 / 6) ∧
      (∑' k : ℕ, 1 / (k : ℝ) ^ 4 = Real.pi ^ 4 / 90) ∧
      (∑' k : ℕ, 1 / (k : ℝ) ^ 6 = Real.pi ^ 6 / 945) ∧
      (∑' k : ℕ, 1 / (k : ℝ) ^ 8 = Real.pi ^ 8 / 9450) := by
  refine ⟨hasSum_zeta_two.tsum_eq, hasSum_zeta_four.tsum_eq, ?_, ?_⟩
  · have h := eq6 3 (by norm_num)
    rw [show 2 * 3 = 6 from rfl, bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      bernoulli'_six] at h
    rw [h]
    norm_num [Nat.factorial]
    ring
  · have h := eq6 4 (by norm_num)
    rw [show 2 * 4 = 8 from rfl, bernoulli_eq_bernoulli'_of_ne_one (by norm_num),
      bernoulli'_eight] at h
    rw [h]
    norm_num [Nat.factorial]
    ring

/-- Eq. (8) of Section 1.2.7: the sum of `H_1, ..., H_n` is `(n + 1) H_n - n`. -/
theorem eq8 (n : ℕ) : ∑ k ∈ Icc 1 n, harmonic k = (n + 1) * harmonic n - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, harmonic_succ]
    push_cast
    field_simp
    ring

/-- Eq. (9) of Section 1.2.7: the sum of `C(k, m) H_k` for `k` from `1` to `n` is `C(n+1, m+1) (H_(n+1) - 1 / (m+1))`. -/
theorem eq9 (m n : ℕ) :
    ∑ k ∈ Icc 1 n, (k.choose m : ℚ) * harmonic k =
      ((n + 1).choose (m + 1) : ℚ) * (harmonic (n + 1) - 1 / ((m : ℚ) + 1)) := by
  induction n with
  | zero =>
    rcases m with _ | m
    · simp
    · simp
      left
      exact Nat.choose_eq_zero_of_lt (by omega)
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, harmonic_succ (n + 1)]
    have h1 : ((n + 1 + 1).choose (m + 1) : ℚ) = ((n + 1).choose m : ℚ) + ((n + 1).choose (m + 1) : ℚ) := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    have h2 : ((n : ℚ) + 1 + 1) * ((n + 1).choose m : ℚ) =
        ((n + 1 + 1).choose (m + 1) : ℚ) * ((m : ℚ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (n + 1) m
    have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hn : ((n : ℚ) + 1 + 1) ≠ 0 := by positivity
    have h3 : ((n + 1 + 1).choose (m + 1) : ℚ) / ((n : ℚ) + 1 + 1) =
        ((n + 1).choose m : ℚ) / ((m : ℚ) + 1) := by
      rw [div_eq_div_iff hn hm]; linarith
    have e1 : ((n + 1 + 1).choose (m + 1) : ℚ) * ((n : ℚ) + 1 + 1)⁻¹ =
        ((n + 1).choose m : ℚ) * ((m : ℚ) + 1)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv]; exact h3
    push_cast
    rw [h1] at e1 ⊢
    simp only [one_div]
    linear_combination (-1) * e1

/-- The sum `S_n = ∑ C(n, k) x^k H_k` of Section 1.2.7, over the real numbers. -/
noncomputable def S (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℝ) * x ^ k * (harmonic k : ℝ)

/-- The recurrence for `S_n` in the proof of Theorem A of Section 1.2.7: `S_(n+1) = (x+1) S_n + ((x+1)^(n+1) - 1) / (n+1)`. -/
theorem S_succ (x : ℝ) (n : ℕ) :
    S x (n + 1) = (x + 1) * S x n + ((x + 1) ^ (n + 1) - 1) / (n + 1) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  -- the three parts of the Pascal split
  have hA : ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℝ) * x ^ (k + 1) * (harmonic (k + 1) : ℝ) =
      S x n := by
    unfold S
    rw [sum_range_succ _ n, sum_range_succ' (fun k => (n.choose k : ℝ) * x ^ k * (harmonic k : ℝ)) n]
    simp
  have hB : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * x ^ (k + 1) * (harmonic k : ℝ) =
      x * S x n := by
    unfold S
    rw [mul_sum]
    exact sum_congr rfl (fun k _ => by ring)
  have hC : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * x ^ (k + 1) * (1 / ((k : ℝ) + 1)) =
      ((x + 1) ^ (n + 1) - 1) / (n + 1) := by
    have h1 : ∀ k ∈ range (n + 1), (n.choose k : ℝ) * x ^ (k + 1) * (1 / ((k : ℝ) + 1)) =
        ((n + 1).choose (k + 1) : ℝ) * x ^ (k + 1) / (n + 1) := by
      intro k _
      have h := Nat.add_one_mul_choose_eq n k
      have h' : ((n : ℝ) + 1) * (n.choose k : ℝ) = ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
        exact_mod_cast h
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      linear_combination x ^ (k + 1) * h'
    rw [sum_congr rfl h1, ← sum_div]
    congr 1
    have := add_pow x 1 (n + 1)
    rw [sum_range_succ'] at this
    simp only [one_pow, mul_one, Nat.choose_zero_right, pow_zero, Nat.cast_one] at this
    rw [show (x + 1) ^ (n + 1) = _ from this]
    have e : ∀ k ∈ range (n + 1), x ^ (k + 1) * ((n + 1).choose (k + 1) : ℝ) =
        ((n + 1).choose (k + 1) : ℝ) * x ^ (k + 1) := fun k _ => mul_comm _ _
    rw [sum_congr rfl e]
    ring
  rw [show S x (n + 1) = ∑ k ∈ range (n + 1 + 1), ((n + 1).choose k : ℝ) * x ^ k * (harmonic k : ℝ)
    from rfl, sum_range_succ' _ (n + 1)]
  have split : ∀ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℝ) * x ^ (k + 1) * (harmonic (k + 1) : ℝ) =
      (n.choose k : ℝ) * x ^ (k + 1) * (harmonic k : ℝ) +
      (n.choose k : ℝ) * x ^ (k + 1) * (1 / ((k : ℝ) + 1)) +
      (n.choose (k + 1) : ℝ) * x ^ (k + 1) * (harmonic (k + 1) : ℝ) := by
    intro k _
    rw [Nat.choose_succ_succ, harmonic_succ]
    push_cast
    have : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [sum_congr rfl split, sum_add_distrib, sum_add_distrib, hA, hB, hC]
  simp
  ring

/-- Eq. (10) of Section 1.2.7: `S_n / (x+1)^n = H_n - ∑_{k=1}^n 1 / (k (x+1)^k)`, for `x ≠ -1`. -/
theorem eq10 (x : ℝ) (hx : x + 1 ≠ 0) (n : ℕ) :
    S x n / (x + 1) ^ n =
      (harmonic n : ℝ) - ∑ k ∈ Icc 1 n, 1 / ((k : ℝ) * (x + 1) ^ k) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S_succ, sum_Icc_succ_top (by omega), harmonic_succ]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hp : (x + 1) ^ n ≠ 0 := pow_ne_zero _ hx
    have : S x n = (x + 1) ^ n * ((harmonic n : ℝ) - ∑ k ∈ Icc 1 n, 1 / ((k : ℝ) * (x + 1) ^ k)) := by
      rw [← ih]; field_simp
    rw [this]
    push_cast
    field_simp
    ring

/-- The term `k = 0` of `S_n` is zero, so the sum may start at `k = 1`. -/
theorem S_eq_Icc (x : ℝ) (n : ℕ) :
    S x n = ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * x ^ k * (harmonic k : ℝ) := by
  unfold S
  rw [sum_range_succ', show Icc 1 n = Ico 1 (n + 1) from rfl, sum_Ico_eq_sum_range]
  simp [add_comm]

/-- Theorem A of Section 1.2.7: for `x > 0`, the sum of `C(n,k) x^k H_k` is `(x+1)^n (H_n - ln (1 + 1/x))` plus an error term `ε` with `0 < ε < 1 / (x (n+1))`. -/
theorem theoremA (x : ℝ) (hx : 0 < x) (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / (x * (n + 1)) ∧
      ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * x ^ k * (harmonic k : ℝ) =
        (x + 1) ^ n * ((harmonic n : ℝ) - Real.log (1 + 1 / x)) + ε := by
  set y : ℝ := 1 / (x + 1) with hy
  have hx1 : 0 < x + 1 := by linarith
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one hx1]; linarith
  have hlog : -Real.log (1 - y) = Real.log (1 + 1 / x) := by
    have : 1 - y = (1 + 1 / x)⁻¹ := by
      rw [hy]; field_simp; ring
    rw [this, Real.log_inv, neg_neg]
  set f : ℕ → ℝ := fun j => y ^ (j + 1) / ((j : ℝ) + 1) with hf
  have hs : HasSum f (Real.log (1 + 1 / x)) := by
    rw [← hlog]
    exact Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hy0]; exact hy1)
  have hsum := hs.summable
  have hsplit := hsum.sum_add_tsum_nat_add n
  set T : ℝ := ∑' i, f (i + n) with hT
  rw [hs.tsum_eq] at hsplit
  have hfn : ∑ j ∈ range n, f j = ∑ k ∈ Icc 1 n, 1 / ((k : ℝ) * (x + 1) ^ k) := by
    rw [show Icc 1 n = Ico 1 (n + 1) from rfl, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine sum_congr rfl (fun j _ => ?_)
    rw [hf]
    simp only
    rw [hy, div_pow, one_pow]
    push_cast
    field_simp
    ring
  have hpos : ∀ j, 0 < f j := fun j => by rw [hf]; positivity
  have hTpos : 0 < T := (hsum.comp_injective (add_left_injective n)).tsum_pos
      (fun i => (hpos _).le) 0 (hpos _)
  have hg : Summable (fun i : ℕ => y ^ (n + 1) / ((n : ℝ) + 1) * y ^ i) :=
    (summable_geometric_of_lt_one hy0.le hy1).mul_left _
  have hxy : (x + 1) * y = 1 := by rw [hy]; field_simp
  have h1y : 1 - y = x * y := by nlinarith
  have hle : ∀ i : ℕ, f (i + n) ≤ y ^ (n + 1) / ((n : ℝ) + 1) * y ^ i := by
    intro i
    simp only [hf]
    push_cast
    rw [show y ^ (i + n + 1) = y ^ (n + 1) * y ^ i by ring, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hTlt : T < ∑' i : ℕ, y ^ (n + 1) / ((n : ℝ) + 1) * y ^ i := by
    refine Summable.tsum_lt_tsum_of_nonneg (i := 1) (fun i => (hpos _).le) hle ?_ hg
    simp only [hf]
    push_cast
    rw [show y ^ (1 + n + 1) = y ^ (n + 1) * y ^ 1 by ring, div_mul_eq_mul_div]
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    linarith
  have hgeom : ∑' i : ℕ, y ^ (n + 1) / ((n : ℝ) + 1) * y ^ i = y ^ n / ((n + 1) * x) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hy0.le hy1, h1y, pow_succ]
    field_simp
  refine ⟨(x + 1) ^ n * T, by positivity, ?_, ?_⟩
  · calc (x + 1) ^ n * T < (x + 1) ^ n * (y ^ n / ((n + 1) * x)) := by
          rw [← hgeom]; exact mul_lt_mul_of_pos_left hTlt (by positivity)
      _ = 1 / (x * (n + 1)) := by
          have h1 : (x + 1) ^ n * y ^ n = 1 := by rw [← mul_pow, hxy, one_pow]
          rw [← mul_div_assoc, h1, mul_comm x]
  · have hS := (div_eq_iff (pow_ne_zero n hx1.ne')).1 (eq10 x hx1.ne' n)
    rw [← S_eq_Icc, hS, ← hfn]
    have : ∑ j ∈ range n, f j = Real.log (1 + 1 / x) - T := by linarith
    rw [this]
    ring

end TAOCP.S1_2_7
