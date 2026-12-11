/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_4.Ex7

namespace TAOCP.S4_2_4.Ex7

open Filter Topology Real Set

/-- The key bound. Let `F` be nondecreasing with values in `[0, 1]` on the positive reals, let
`β > 0` and `0 < r₁ ≤ r₂ ≤ β r₁`. If `∑_m (F(β ^ m r₂) - F(β ^ m r₁)) = c`, then
`c ≤ F(r₂ / β) + 1 - F(r₁)`: the terms with `m ≥ 0` telescope below `1 - F(r₁)` and those with
`m < 0` below `F(r₂ / β)`. -/
theorem sum_le {F : ℝ → ℝ} (hmono : Monotone F) (hF0 : ∀ x, 0 < x → 0 ≤ F x)
    (hF1 : ∀ x, F x ≤ 1) {β r₁ r₂ c : ℝ} (hβ : 0 < β) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (hr : r₂ ≤ β * r₁)
    (hc : HasSum (fun m : ℤ => F (β ^ m * r₂) - F (β ^ m * r₁)) c) :
    c ≤ F (β⁻¹ * r₂) + 1 - F r₁ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  set H : ℕ → ℝ := fun n => F (β ^ n * r₁) with hH
  set G : ℕ → ℝ := fun n => F ((β ^ (n + 1))⁻¹ * r₂) with hG
  have t1 : ∀ n : ℕ, F (β ^ (n : ℤ) * r₂) - F (β ^ (n : ℤ) * r₁) ≤ H (n + 1) - H n := by
    intro n
    simp only [hH, zpow_natCast]
    have : β ^ n * r₂ ≤ β ^ (n + 1) * r₁ := by
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    linarith [hmono this]
  have t2 : ∀ n : ℕ, F (β ^ (-((n : ℤ) + 1)) * r₂) - F (β ^ (-((n : ℤ) + 1)) * r₁) ≤
      G n - G (n + 1) := by
    intro n
    have e : β ^ (-((n : ℤ) + 1)) = (β ^ (n + 1))⁻¹ := by
      rw [zpow_neg, ← Nat.cast_succ, zpow_natCast]
    rw [e]
    simp only [hG]
    have : (β ^ (n + 1 + 1))⁻¹ * r₂ ≤ (β ^ (n + 1))⁻¹ * r₁ := by
      rw [pow_succ _ (n + 1), mul_inv, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [inv_mul_le_iff₀ hβ]
      exact hr
    linarith [hmono this]
  have hsum := hc.nat_add_neg_add_one.tendsto_sum_nat
  refine le_of_tendsto' hsum (fun N => ?_)
  calc ∑ n ∈ Finset.range N, ((F (β ^ (n : ℤ) * r₂) - F (β ^ (n : ℤ) * r₁)) +
        (F (β ^ (-((n : ℤ) + 1)) * r₂) - F (β ^ (-((n : ℤ) + 1)) * r₁)))
      ≤ ∑ n ∈ Finset.range N, ((H (n + 1) - H n) + (G n - G (n + 1))) :=
        Finset.sum_le_sum (fun n _ => add_le_add (t1 n) (t2 n))
    _ = (H N - H 0) + (G 0 - G N) := by
        rw [Finset.sum_add_distrib, Finset.sum_range_sub, Finset.sum_range_sub']
    _ ≤ F (β⁻¹ * r₂) + 1 - F r₁ := by
        have h1 : H N ≤ 1 := hF1 _
        have h2 : H 0 = F r₁ := by simp [hH]
        have h3 : G 0 = F (β⁻¹ * r₂) := by simp [hG]
        have h4 : 0 ≤ G N := hF0 _ (by positivity)
        linarith

theorem solved : statement := by
  rintro ⟨F, hmono, h0, h1, hF⟩
  have hF0 : ∀ x, 0 < x → 0 ≤ F x := by
    intro x hx
    refine le_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with y hy
    exact hmono hy.2.le
  have hF1 : ∀ x, F x ≤ 1 := by
    intro x
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hmono hy
  set c : ℝ := (log 3 - log 2) / log 6 with hcdef
  have hc : 0 < c := by
    apply div_pos
    · linarith [log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)]
    · exact log_pos (by norm_num)
  have hlim1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall (fun k => by simp only [mem_Ioi]; positivity)⟩
  have hlim2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ea : ∀ᶠ k : ℕ in atTop, F ((1 / 2 : ℝ) ^ k) < c / 3 :=
    (h0.comp hlim1).eventually (gt_mem_nhds (by linarith))
  have eb : ∀ᶠ k : ℕ in atTop, 1 - c / 3 < F ((2 : ℝ) ^ k) :=
    (h1.comp hlim2).eventually (lt_mem_nhds (by linarith))
  obtain ⟨k, hk1, hka, hkb⟩ := ((eventually_ge_atTop 1).and (ea.and eb)).exists
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have hB : 2 ≤ 6 ^ k := le_trans (by norm_num) (Nat.le_self_pow (by omega) 6)
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h23 : (2 : ℝ) ^ k ≤ 3 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h36 : (3 : ℝ) ^ k ≤ 6 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hs2 := hF (6 ^ k) hB ((3 : ℝ) ^ k) (by linarith) (by push_cast; exact h36)
  have hs1 := hF (6 ^ k) hB ((2 : ℝ) ^ k) h2 (by push_cast; linarith)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hs1 hs2
  have hval : logb (6 ^ k) ((3 : ℝ) ^ k) - logb (6 ^ k) ((2 : ℝ) ^ k) = c := by
    rw [logb, logb, log_pow, log_pow, log_pow, mul_div_mul_left _ _ hk0,
      mul_div_mul_left _ _ hk0, ← sub_div]
  have hd : HasSum (fun m : ℤ => F (((6 : ℝ) ^ k) ^ m * 3 ^ k) - F (((6 : ℝ) ^ k) ^ m * 2 ^ k))
      c := by
    rw [← hval]
    convert hs2.sub hs1 using 1
    ext m
    ring
  have key := sum_le hmono hF0 hF1 (by positivity) (by positivity) h23
    (by nlinarith [h36, h2, pow_pos (by norm_num : (0 : ℝ) < 6) k]) hd
  have e1 : ((6 : ℝ) ^ k)⁻¹ * 3 ^ k = (1 / 2) ^ k := by
    rw [← inv_pow, ← mul_pow]
    norm_num
  rw [e1] at key
  linarith

end TAOCP.S4_2_4.Ex7
