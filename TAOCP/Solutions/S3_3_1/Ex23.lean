/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_1.Ex23

namespace TAOCP.S3_3_1.Ex23

theorem solved : statement := by
  intro m u hu j hj
  refine ⟨⟨j, rfl, rfl⟩, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  exact ksPlusMax_bucket hu hj hi

end TAOCP.S3_3_1.Ex23
