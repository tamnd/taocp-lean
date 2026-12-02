/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_5_3.Ex39

/-! # Exercise 4.5.3-39: a solution -/

namespace TAOCP.S4_5_3.Ex39

/-- The solution of exercise 4.5.3-39. -/
theorem solved : statement := by
  refine ⟨⟨by norm_num [answer], 96, by norm_num [answer], by norm_num [answer]⟩, ?_⟩
  rintro b ⟨hb, h, h1, h2⟩
  by_contra hlt
  have : b < 287 := by simpa [answer] using hlt
  interval_cases b <;> omega

end TAOCP.S4_5_3.Ex39
