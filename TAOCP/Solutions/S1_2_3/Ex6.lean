/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex6

/-! # Exercise 1.2.3-6: a solution -/

namespace TAOCP.S1_2_3.Ex6

/-- The solution of exercise 1.2.3-6. -/
theorem solved : statement := by
  intro R S a s₁ s₂ s₃ s₄ h
  have hi : (R ∪ S).indicator a + (R ∩ S).indicator a = R.indicator a + S.indicator a :=
    Set.indicator_union_add_inter a R S
  have key : ∀ T : Set ℤ, Summable (fun j : T => a j) ↔ Summable (T.indicator a) :=
    fun T => summable_subtype_iff_indicator
  simp only [s₁, s₂, s₃, s₄, key] at h
  have all : Summable (R.indicator a) ∧ Summable (S.indicator a) ∧
      Summable ((R ∪ S).indicator a) ∧ Summable ((R ∩ S).indicator a) := by
    have e1 : (R ∩ S).indicator a = R.indicator a + S.indicator a - (R ∪ S).indicator a := by
      rw [← hi]; ring
    have e2 : (R ∪ S).indicator a = R.indicator a + S.indicator a - (R ∩ S).indicator a := by
      rw [← hi]; ring
    have e3 : S.indicator a = (R ∪ S).indicator a + (R ∩ S).indicator a - R.indicator a := by
      rw [hi]; ring
    have e4 : R.indicator a = (R ∪ S).indicator a + (R ∩ S).indicator a - S.indicator a := by
      rw [hi]; ring
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h2, h3, h4⟩
    · exact ⟨h1, h2, h3, by rw [e1]; exact (h1.add h2).sub h3⟩
    · exact ⟨h1, h2, by rw [e2]; exact (h1.add h2).sub h4, h4⟩
    · exact ⟨h1, by rw [e3]; exact (h3.add h4).sub h1, h3, h4⟩
    · exact ⟨by rw [e4]; exact (h3.add h4).sub h2, h2, h3, h4⟩
  obtain ⟨h1, h2, h3, h4⟩ := all
  rw [tsum_subtype R a, tsum_subtype S a, tsum_subtype (R ∪ S) a, tsum_subtype (R ∩ S) a,
    ← h1.tsum_add h2, ← h3.tsum_add h4]
  exact tsum_congr fun b => (congrFun hi b).symm

end TAOCP.S1_2_3.Ex6
