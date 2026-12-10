/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_4_1.Ex4

namespace TAOCP.S3_4_1.Ex4

theorem solved : statement := fun _ _ _ _ _ _ hX hY h x =>
  ⟨TAOCP.S3_4_1.measureReal_max_le h x, TAOCP.S3_4_1.measureReal_min_le hX hY h x⟩

end TAOCP.S3_4_1.Ex4
