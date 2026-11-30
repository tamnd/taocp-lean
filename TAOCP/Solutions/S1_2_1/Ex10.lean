/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_1.Ex10

/-! # Exercise 1.2.1-10: a solution -/

namespace TAOCP.S1_2_1.Ex10

/-- The solution of exercise 1.2.1-10. -/
theorem solved : statement := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 3 < 2 * k ^ 3 := by nlinarith [sq_nonneg (k : ℕ), pow_pos (by omega : 0 < k) 2]
    calc (k + 1) ^ 3 < 2 * k ^ 3 := h1
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

end TAOCP.S1_2_1.Ex10
