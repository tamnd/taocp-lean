/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_10.Ex19

/-! # Exercise 1.2.10-19: a solution -/

namespace TAOCP.S1_2_10.Ex19

/-- The solution of exercise 1.2.10-19. -/
theorem solved : statement := by
  intro n a k
  constructor
  · intro h j hj
    by_contra hc
    push_neg at hc
    rcases hc.lt_or_eq with hlt | heq
    · have h1 := h _ hlt
      rw [Equiv.apply_symm_apply] at h1
      exact absurd hj (not_lt.2 h1.le)
    · have e : a k = j := by rw [← heq, Equiv.apply_symm_apply]
      rw [e] at hj
      exact lt_irrefl _ hj
  · intro h j hj
    by_contra hc
    push_neg at hc
    rcases hc.lt_or_eq with hlt | heq
    · have h1 := h _ hlt
      rw [Equiv.symm_apply_apply] at h1
      exact absurd hj (not_lt.2 h1.le)
    · have := a.injective heq
      subst this
      exact lt_irrefl _ hj

end TAOCP.S1_2_10.Ex19
