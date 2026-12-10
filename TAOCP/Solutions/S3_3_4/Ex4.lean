/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_4.Ex4

namespace TAOCP.S3_3_4.Ex4

open TAOCP.S3_3_4

theorem solved : statement := by
  intro m a u₁₁ u₁₂ u₂₁ u₂₂ hm h1 h2 hdet
  have hspan : ∀ y : ℤ × ℤ, InSpan (u₁₁, u₁₂) (u₂₁, u₂₂) y ↔ m ∣ y.1 + a * y.2 :=
    inSpan_iff_of_det hm.ne' h1 h2 (by simp only [det2]; linarith)
  have ha : ∀ y₁ y₂ : ℤ, m ∣ y₁ + a * y₂ →
      ∃ x₁ x₂ : ℤ, y₁ = x₁ * u₁₁ + x₂ * u₂₁ ∧ y₂ = x₁ * u₁₂ + x₂ * u₂₂ := by
    intro y₁ y₂ hy
    obtain ⟨x₁, x₂, hx⟩ := (hspan (y₁, y₂)).2 hy
    exact ⟨x₁, x₂, (Prod.mk.inj hx).1, (Prod.mk.inj hx).2⟩
  refine ⟨ha, fun hB hC y₁ y₂ hy hne => ?_⟩
  obtain ⟨x₁, x₂, rfl, rfl⟩ := ha y₁ y₂ hy
  have hx : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp at hne
  have hred : Reduced (u₁₁, u₁₂) (u₂₁, u₂₂) := by
    simp only [Reduced, dot2]
    constructor
    · nlinarith
    · nlinarith
  have := reduced_le hred x₁ x₂ hx
  simp only [dot2] at this
  nlinarith

end TAOCP.S3_3_4.Ex4
