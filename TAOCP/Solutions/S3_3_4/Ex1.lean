/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_4.Ex1

namespace TAOCP.S3_3_4.Ex1

open TAOCP.S3_3_4

theorem solved : statement := by
  intro m a hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : nu m a 1 = m := by rw [nu_one hm.ne', abs_of_pos hm']
  refine ⟨h1, ?_⟩
  rw [mu_one, h1]
  field_simp

end TAOCP.S3_3_4.Ex1
