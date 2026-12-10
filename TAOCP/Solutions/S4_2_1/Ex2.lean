/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_1.Ex2

namespace TAOCP.S4_2_1.Ex2

theorem solved : statement := by
  intro b p q E hb hp hE
  have hB : (1 : ℝ) < b := by exact_mod_cast hb
  have hB0 : (0 : ℝ) < b := by linarith
  have hP0 : (0 : ℝ) < (b : ℝ) ^ p := pow_pos hB0 p
  have hP : (1 : ℝ) < (b : ℝ) ^ p := one_lt_pow₀ hB (by omega)
  have hneg : (b : ℝ) ^ (-(p : ℤ)) = ((b : ℝ) ^ p)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hfm : 0 < 1 - ((b : ℝ) ^ p)⁻¹ := by
    have := inv_lt_one_of_one_lt₀ hP
    linarith
  have hbz : (2 : ℤ) ≤ b := by omega
  have hq1 : (1 : ℤ) ≤ (b : ℤ) ^ (p - 1) := one_le_pow₀ (by omega)
  have hpow : (b : ℤ) ^ p = (b : ℤ) ^ (p - 1) * b := by
    rw [← pow_succ]
    congr 1
    omega
  have hNmax : Normalized b p (1 - ((b : ℝ) ^ p)⁻¹) := by
    refine normalized_of_mul hb hp ((b : ℤ) ^ p - 1) ?_ ?_ ?_
    · push_cast
      rw [mul_sub, mul_one, mul_inv_cancel₀ hP0.ne']
    · rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    · rw [abs_of_nonneg (by nlinarith)]
      linarith
  have hfpos : ∀ (e : ℤ) (f : ℝ), 0 < f * (b : ℝ) ^ (e - q) → 0 < f := by
    intro e f h
    by_contra h'
    push_neg at h'
    nlinarith [zpow_pos hB0 (e - q)]
  have hup : ∀ (e : ℤ) (f : ℝ), e ≤ E → IsFrac b p f → 0 < f * (b : ℝ) ^ (e - q) →
      f * (b : ℝ) ^ (e - q) ≤ (b : ℝ) ^ (E - q) * (1 - (b : ℝ) ^ (-(p : ℤ))) := by
    intro e f heE hf hx
    have hf0 := hfpos e f hx
    have hfle : f ≤ 1 - ((b : ℝ) ^ p)⁻¹ := by
      have := IsFrac.abs_add_le hb hf
      rw [abs_of_pos hf0] at this
      linarith
    rw [hneg]
    calc f * (b : ℝ) ^ (e - q) ≤ (1 - ((b : ℝ) ^ p)⁻¹) * (b : ℝ) ^ (e - q) :=
          mul_le_mul_of_nonneg_right hfle (zpow_pos hB0 _).le
      _ ≤ (1 - ((b : ℝ) ^ p)⁻¹) * (b : ℝ) ^ (E - q) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hB.le (by omega)) hfm.le
      _ = _ := mul_comm _ _
  have hlow : ∀ (e : ℤ) (f : ℝ), 0 ≤ e → IsFrac b p f → 0 < f * (b : ℝ) ^ (e - q) →
      (b : ℝ) ^ (-q - p) ≤ f * (b : ℝ) ^ (e - q) := by
    intro e f he hf hx
    have hf0 := hfpos e f hx
    obtain ⟨⟨m, hm⟩, -⟩ := hf
    have hm1 : (1 : ℝ) ≤ m := by
      have h0 : (0 : ℝ) < m := by
        rw [← hm]
        exact mul_pos hP0 hf0
      have h0' : (0 : ℤ) < m := by exact_mod_cast h0
      exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    have hfge : ((b : ℝ) ^ p)⁻¹ ≤ f := by
      have h := mul_le_mul_of_nonneg_left hm1 (inv_pos.2 hP0).le
      rwa [mul_one, ← hm, inv_mul_cancel_left₀ hP0.ne'] at h
    rw [show -q - (p : ℤ) = -(p : ℤ) + -q by ring, zpow_add₀ hB0.ne', hneg]
    calc ((b : ℝ) ^ p)⁻¹ * (b : ℝ) ^ (-q) ≤ f * (b : ℝ) ^ (-q) :=
          mul_le_mul_of_nonneg_right hfge (zpow_pos hB0 _).le
      _ ≤ f * (b : ℝ) ^ (e - q) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hB.le (by omega)) hf0.le
  have hlowN : ∀ (e : ℤ) (f : ℝ), 0 ≤ e → Normalized b p f → 0 < f * (b : ℝ) ^ (e - q) →
      (b : ℝ) ^ (-q - 1) ≤ f * (b : ℝ) ^ (e - q) := by
    intro e f he hf hx
    have hf0 := hfpos e f hx
    have hfge : (b : ℝ)⁻¹ ≤ f := by
      have := hf.2
      rwa [abs_of_pos hf0] at this
    rw [show -q - 1 = -1 + -q by ring, zpow_add₀ hB0.ne', zpow_neg_one]
    calc (b : ℝ)⁻¹ * (b : ℝ) ^ (-q) ≤ f * (b : ℝ) ^ (-q) :=
          mul_le_mul_of_nonneg_right hfge (zpow_pos hB0 _).le
      _ ≤ f * (b : ℝ) ^ (e - q) :=
          mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hB.le (by omega)) hf0.le
  have hmax : 0 < (b : ℝ) ^ (E - q) * (1 - (b : ℝ) ^ (-(p : ℤ))) ∧
      (b : ℝ) ^ (E - q) * (1 - (b : ℝ) ^ (-(p : ℤ))) = val b q (E, 1 - ((b : ℝ) ^ p)⁻¹) := by
    rw [hneg]
    exact ⟨mul_pos (zpow_pos hB0 _) hfm, by simp only [val]; ring⟩
  refine ⟨⟨⟨hmax.1, E, _, hE, le_rfl, hNmax.1, hmax.2⟩, ?_⟩,
    ⟨⟨zpow_pos hB0 _, 0, ((b : ℝ) ^ p)⁻¹, le_rfl, hE, ?_, ?_⟩, ?_⟩,
    ⟨⟨hmax.1, E, _, hE, le_rfl, hNmax, hmax.2⟩, ?_⟩,
    ⟨⟨zpow_pos hB0 _, 0, (b : ℝ)⁻¹, le_rfl, hE, normalized_inv hb hp, ?_⟩, ?_⟩⟩
  · rintro x ⟨hx, e, f, -, heE, hf, rfl⟩
    simp only [val] at hx ⊢
    exact hup e f heE hf hx
  · refine ⟨⟨1, ?_⟩, ?_⟩
    · push_cast
      exact mul_inv_cancel₀ hP0.ne'
    · rw [abs_of_pos (inv_pos.2 hP0)]
      exact inv_lt_one_of_one_lt₀ hP
  · simp only [val]
    rw [zero_sub, show -q - (p : ℤ) = -(p : ℤ) + -q by ring, zpow_add₀ hB0.ne', hneg]
  · rintro x ⟨hx, e, f, he, -, hf, rfl⟩
    simp only [val] at hx ⊢
    exact hlow e f he hf hx
  · rintro x ⟨hx, e, f, -, heE, hf, rfl⟩
    simp only [val] at hx ⊢
    exact hup e f heE hf.1 hx
  · simp only [val]
    rw [zero_sub, show -q - 1 = -1 + -q by ring, zpow_add₀ hB0.ne', zpow_neg_one]
  · rintro x ⟨hx, e, f, he, -, hf, rfl⟩
    simp only [val] at hx ⊢
    exact hlowN e f he hf hx

end TAOCP.S4_2_1.Ex2
