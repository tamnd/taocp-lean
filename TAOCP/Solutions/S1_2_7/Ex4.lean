/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_7.Ex4

/-! # Exercise 1.2.7-4: a solution -/

namespace TAOCP.S1_2_7.Ex4

namespace a

/-- The solution of exercise 1.2.7-4 (a): the claim fails for `n = 1`. -/
theorem solved : statement := by
  unfold statement answer
  constructor
  · intro h
    have := h 1 one_pos
    simp at this
    exact absurd this (by norm_num)
  · intro h
    exact absurd h (by simp)

end a

namespace b

/-- The solution of exercise 1.2.7-4 (b). -/
theorem solved : statement := by
  unfold statement answer
  constructor
  · intro _
    rfl
  · intro _ n hn
    have h1 := log_add_one_le_harmonic n
    have h2 : Real.log n < Real.log ((n + 1 : ℕ) : ℝ) := by
      apply Real.log_lt_log
      · exact_mod_cast hn
      · push_cast; linarith
    linarith

end b

namespace c

/-- The solution of exercise 1.2.7-4 (c). -/
theorem solved : statement := by
  unfold statement answer
  constructor
  · intro _
    rfl
  · intro _ n hn
    have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
    simp only [Real.eulerMascheroniSeq', if_neg hn.ne'] at h
    linarith

end c

end TAOCP.S1_2_7.Ex4
