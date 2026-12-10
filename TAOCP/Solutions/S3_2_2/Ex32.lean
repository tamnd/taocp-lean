/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_2_2.Ex32

namespace TAOCP.S3_2_2.Ex32

theorem solved : statement := fun _ _ h =>
  ⟨fun n => (TAOCP.S3_2_2.lagged_subsequences h n).1,
    fun n => (TAOCP.S3_2_2.lagged_subsequences h n).2⟩

end TAOCP.S3_2_2.Ex32
