/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_1.Ex5

/-! # Exercise 1.2.1-5: a solution -/

namespace TAOCP.S1_2_1.Ex5

/-- The solution of exercise 1.2.1-5. -/
theorem solved : statement := by
  have key : ∀ p : ℕ, 1 < p → IsPrime p ∨ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = p := by
    intro p hp
    by_cases h : IsPrime p
    · exact Or.inl h
    · right
      unfold IsPrime at h
      push_neg at h
      obtain ⟨d, hd0, hdp, h1, h2⟩ := h hp
      obtain ⟨e, he⟩ := hdp
      have hdpos : 0 < d := hd0
      have hepos : 0 < e := by
        rcases Nat.eq_zero_or_pos e with rfl | h
        · omega
        · exact h
      refine ⟨d, e, by omega, ?_, he.symm⟩
      by_contra hle
      have : e = 1 := by omega
      subst this
      simp at he
      exact h2 he.symm
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases key n hn with h | ⟨a, b, ha, hb, hab⟩
    · exact ⟨[n], by simp, by simpa using h, by simp⟩
    · have ha' : a < n := by nlinarith
      have hb' : b < n := by nlinarith
      obtain ⟨l1, h1, p1, e1⟩ := ih a ha' ha
      obtain ⟨l2, h2, p2, e2⟩ := ih b hb' hb
      refine ⟨l1 ++ l2, by simp [h1], ?_, by simp [e1, e2, hab]⟩
      intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact p1 p h
      · exact p2 p h

end TAOCP.S1_2_1.Ex5
