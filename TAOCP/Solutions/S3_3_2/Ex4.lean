/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_2.Ex4

namespace TAOCP.S3_3_2.Ex4

theorem solved : statement := fun _ _ _ _ A r t => ⟨gap_prob A r, gap_prob_ge A t⟩

end TAOCP.S3_3_2.Ex4
