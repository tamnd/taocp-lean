/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_5.Ex3
import TAOCP.V3.S6_5

namespace TAOCP.S6_5.Ex3

open Finset Flavor

/-- The flavorings whose codes lie inside the code of Old-Fashioned Sugar Cookies. -/
theorem covered_sugar (f : Flavor) :
    f.code ⊆ sigCode sugarCookies ↔ f ∈ ({anise, honey, nutmeg, vanilla} : Finset Flavor) := by
  revert f
  decide +kernel

/-- The flavorings whose codes lie inside the code of Oatmeal-Date Bars are its own. -/
theorem covered_dates (f : Flavor) : f.code ⊆ sigCode dateBars ↔ f ∈ dateBars := by
  revert f
  decide +kernel

theorem solved : statement := by
  refine ⟨fun Q => ?_, fun Q => ?_⟩
  · unfold FalseDrop
    rw [sigCode_subset_iff]
    simp only [covered_sugar]
    change Q ⊆ _ ∧ ¬ Q ⊆ _ ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hn
      rw [not_or] at hn
      apply h2
      intro f hf
      have := h1 hf
      simp only [mem_insert, mem_singleton] at this
      simp only [sugarCookies, mem_insert, mem_singleton]
      rcases this with rfl | rfl | rfl | rfl
      · exact absurd hf hn.1
      · exact absurd hf hn.2
      · simp
      · simp
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h => ?_⟩
      rcases h2 with h2 | h2
      · have := h h2
        simp [sugarCookies] at this
      · have := h h2
        simp [sugarCookies] at this
  · unfold FalseDrop
    rw [sigCode_subset_iff]
    simp only [covered_dates]
    exact fun h => h.2 h.1

end TAOCP.S6_5.Ex3
