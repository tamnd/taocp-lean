/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex29

/-! # Exercise 1.2.4-29: a solution -/

namespace TAOCP.S1_2_4.Ex29

/-- The solution of exercise 1.2.4-29. -/
theorem solved : statement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c r s _ _ _
    push_cast
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro r s hr hs hc
    have key : ∀ n : ℕ, (∀ k : ℕ, 1 < k → ¬ k ^ 2 ∣ n) ↔ Squarefree n := by
      intro n
      constructor
      · intro h x hx
        by_contra hu
        rcases Nat.lt_or_ge 1 x with h1 | h1
        · exact h x h1 (by rw [pow_two]; exact hx)
        · interval_cases x
          · simp at hx; exact h 2 (by norm_num) (by simp [hx])
          · exact hu isUnit_one
      · intro h k hk hd
        have := h k (by rw [← pow_two]; exact hd)
        have := Nat.isUnit_iff.1 this
        omega
    have hsq : ∀ n, squareFree n = if Squarefree n then 1 else 0 := by
      intro n
      unfold squareFree
      by_cases h : Squarefree n
      · rw [if_pos ((key n).2 h), if_pos h]
      · rw [if_neg (fun h' => h ((key n).1 h')), if_neg h]
    beta_reduce
    rw [hsq r, hsq s, hsq (r * s)]
    by_cases h1 : Squarefree r <;> by_cases h2 : Squarefree s <;>
      simp [h1, h2, Nat.squarefree_mul_iff, hc]
  · intro c r s _ _ hc
    beta_reduce
    rw [hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors, pow_add]
  · intro f g hf hg r s hr hs hc
    simp only [hf r s hr hs hc, hg r s hr hs hc]
    ring

end TAOCP.S1_2_4.Ex29
