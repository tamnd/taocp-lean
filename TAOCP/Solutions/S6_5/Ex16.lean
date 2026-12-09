/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_5.Ex16
import TAOCP.V3.S6_5

namespace TAOCP.S6_5.Ex16

open Finset

theorem solved : statement := by
  intro α _ V B h
  refine ⟨h.triple_counts.2, fun b hb b₁ hb₁ b₂ hb₂ h₁ h₂ hsub => ?_⟩
  have e₁ := h.card_inter_le hb hb₁ h₁
  have e₂ := h.card_inter_le hb hb₂ h₂
  have hu : b = (b ∩ b₁) ∪ (b ∩ b₂) := by
    rw [← inter_union_distrib_left, inter_eq_left.2 hsub]
  have := card_union_le (b ∩ b₁) (b ∩ b₂)
  rw [← hu, (h.1 b hb).2] at this
  omega

end TAOCP.S6_5.Ex16
