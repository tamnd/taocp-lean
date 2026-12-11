/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_4.Ex9

namespace TAOCP.S4_2_4.Ex9

open Filter Topology

/-- Averaging never changes the value at `1`. -/
theorem value_one (P : ℕ → ℕ → ℝ)
    (hP : ∀ m n, 1 ≤ n → P (m + 1) n = (∑ k ∈ Finset.Icc 1 n, P m k) / n) (m : ℕ) :
    P m 1 = P 0 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [hP m 1 le_rfl, ← ih]; simp

/-- Each averaging step shrinks the distance to `P₀(1)` on `1, ..., n` by the factor
`1 - 1 / n`, because the term at `1` contributes nothing. -/
theorem dist_le (P : ℕ → ℕ → ℝ)
    (hP : ∀ m n, 1 ≤ n → P (m + 1) n = (∑ k ∈ Finset.Icc 1 n, P m k) / n) {n : ℕ}
    (hn : 1 ≤ n) (m k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    |P m k - P 0 1| ≤ (1 - 1 / (n : ℝ)) ^ m * ∑ j ∈ Finset.Icc 1 n, |P 0 j - P 0 1| := by
  set M := ∑ j ∈ Finset.Icc 1 n, |P 0 j - P 0 1|
  set q : ℝ := 1 - 1 / n with hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 ≤ q := by
    rw [hq, sub_nonneg, div_le_one hn0]
    exact_mod_cast hn
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  induction m generalizing k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact Finset.single_le_sum (f := fun j => |P 0 j - P 0 1|) (fun j _ => abs_nonneg _)
      (Finset.mem_Icc.2 ⟨hk1, hkn⟩)
  | succ m ih =>
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hsum : P (m + 1) k - P 0 1 = (∑ j ∈ Finset.Icc 1 k, (P m j - P 0 1)) / k := by
      rw [hP m k hk1, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ (P 0 1) hk0.ne']
    have hb : ∑ j ∈ Finset.Icc 1 k, |P m j - P 0 1| ≤ ((k : ℝ) - 1) * (q ^ m * M) := by
      rw [Finset.Icc_eq_cons_Ioc hk1, Finset.sum_cons, value_one P hP m, sub_self, abs_zero,
        zero_add]
      have h := Finset.sum_le_card_nsmul (Finset.Ioc 1 k) (fun j => |P m j - P 0 1|) (q ^ m * M)
        (fun j hj => ih j (Finset.mem_Ioc.1 hj).1.le ((Finset.mem_Ioc.1 hj).2.trans hkn))
      rw [Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hk1, Nat.cast_one] at h
      exact h
    have hqk : (k : ℝ) - 1 ≤ q * k := by
      have h1 : 1 / (n : ℝ) ≤ 1 / k := one_div_le_one_div_of_le hk0 (by exact_mod_cast hkn)
      have h2 : 1 / (k : ℝ) * k = 1 := by field_simp
      have h3 : 1 / (n : ℝ) * k ≤ 1 / k * k := mul_le_mul_of_nonneg_right h1 hk0.le
      rw [hq, sub_mul, one_mul]
      linarith
    have hqm : 0 ≤ q ^ m * M := mul_nonneg (pow_nonneg hq0 m) hM0
    rw [hsum, abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
    calc |∑ j ∈ Finset.Icc 1 k, (P m j - P 0 1)| ≤ ∑ j ∈ Finset.Icc 1 k, |P m j - P 0 1| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((k : ℝ) - 1) * (q ^ m * M) := hb
      _ ≤ (q * k) * (q ^ m * M) := mul_le_mul_of_nonneg_right hqk hqm
      _ = q ^ (m + 1) * M * k := by ring

theorem solved : statement := by
  intro P hP n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn0]
    exact_mod_cast hn
  have hq1 : 1 - 1 / (n : ℝ) < 1 := by
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have ht : Tendsto (fun m => (1 - 1 / (n : ℝ)) ^ m *
      ∑ j ∈ Finset.Icc 1 n, |P 0 j - P 0 1|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const
      (∑ j ∈ Finset.Icc 1 n, |P 0 j - P 0 1|)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) ht
  rw [Real.norm_eq_abs]
  exact dist_le P hP hn m n hn le_rfl

end TAOCP.S4_2_4.Ex9
