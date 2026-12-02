/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_4_2.Ex2

namespace TAOCP.S3_4_2.Ex2

theorem solved : statement := fun _ _ _ hn hu i =>
  (TAOCP.S3_4_2.stateS_inv hn hu i).2.1

end TAOCP.S3_4_2.Ex2
