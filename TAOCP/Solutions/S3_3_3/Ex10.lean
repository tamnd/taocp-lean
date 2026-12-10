/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_3.Ex10

namespace TAOCP.S3_3_3.Ex10

theorem solved : statement := fun h k c _ _ =>
  ⟨TAOCP.S3_3_3.sigma_sub h k c, TAOCP.S3_3_3.sigma_neg_c h k c⟩

end TAOCP.S3_3_3.Ex10
