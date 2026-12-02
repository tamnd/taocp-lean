/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_3_3.Ex9

namespace TAOCP.S5_3_3.Ex9

open TAOCP.S5_3_3

theorem solved : statement := by
  obtain ⟨t, ht, hh⟩ := exists_tree_hs 1 2
  refine ⟨t, ht, ?_⟩
  have : Nat.clog 2 (2 + 2) = 2 := by rw [show (2:ℕ) + 2 = 2 ^ 2 by norm_num]; exact Nat.clog_pow 2 2 (by norm_num)
  rw [this] at hh
  exact hh

end TAOCP.S5_3_3.Ex9
