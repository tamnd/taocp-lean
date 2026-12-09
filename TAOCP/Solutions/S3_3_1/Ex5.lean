/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_1.Ex5

namespace TAOCP.S3_3_1.Ex5

theorem solved : statement := by
  have h2 : √20 ^ 2 = 20 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √20 := Real.sqrt_nonneg 20
  refine ⟨ksPlusSup_ex5, ksMinusSup_ex5, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end TAOCP.S3_3_1.Ex5
