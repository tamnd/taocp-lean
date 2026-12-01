/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex23

/-! # Exercise 1.2.6-23: a solution -/

namespace TAOCP.S1_2_6.Ex23

/-- The factor `term r t k` is zero for `k < 0`. -/
theorem term_of_neg (r t : ℝ) {k : ℤ} (hk : k < 0) : term r t k = 0 := by
  rw [term, if_neg (by omega), binom_of_neg _ (by omega : k - 1 < 0), mul_zero]

/-- The solution of exercise 1.2.6-23. -/
theorem solved : statement := by
  intro r s t n h1 h2
  have hfin : ∀ (s : ℝ) (n : ℤ), (Function.support (fun k : ℤ =>
      term r t k * binom (s - t * (n - k)) (n - k))).Finite := by
    intro s n
    refine (Set.finite_Icc (0 : ℤ) n).subset ?_
    intro k hk
    rw [Function.mem_support] at hk
    constructor
    · by_contra h
      push Not at h
      exact hk (by rw [term_of_neg r t h, zero_mul])
    · by_contra h
      push Not at h
      exact hk (by rw [binom_of_neg _ (by omega : n - k < 0)]; simp)
  have step : rothe r (s + 1) t n = rothe r s t n + rothe r (s - t) t (n - 1) := by
    unfold rothe
    rw [← finsum_add_distrib (hfin s n) (hfin (s - t) (n - 1))]
    refine finsum_congr (fun k => ?_)
    have h9 := eq9 (s + 1 - t * (n - k)) (n - k)
    have e1 : s + 1 - t * (n - k) - 1 = s - t * (n - k) := by ring
    have e2 : (s - t) - t * (((n - 1 : ℤ) : ℝ) - k) = s - t * (n - k) := by push_cast; ring
    have e3 : (n - 1) - k = n - k - 1 := by ring
    rw [e2, e3, h9, e1]
    ring
  rw [step, h1, h2]
  have h9 := eq9 (r + (s + 1) - t * n) n
  have e : r + (s + 1) - t * n - 1 = r + s - t * n := by ring
  have e' : r + (s - t) - t * ((n - 1 : ℤ) : ℝ) = r + s - t * n := by push_cast; ring
  rw [e', h9, e]

end TAOCP.S1_2_6.Ex23
