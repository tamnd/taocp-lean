/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_2.Ex3

namespace TAOCP.S3_3_2.Ex3

theorem solved : statement := by
  intro m p hp0 hp1
  refine ⟨waitProb_hasSum m hp0 hp1, waitProb_mean m hp0 hp1, ?_⟩
  have h : (Real.sqrt ((m + 1) * (1 - p)) / p) ^ 2 = (m + 1) * (1 - p) / p ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]
  rw [h]
  exact waitProb_var m hp0 hp1

end TAOCP.S3_3_2.Ex3
