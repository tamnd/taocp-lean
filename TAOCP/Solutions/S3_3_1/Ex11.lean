/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_1.Ex11

namespace TAOCP.S3_3_1.Ex11

theorem solved : statement := fun _ F x => ⟨ksPlusSup_append F x, ksMinusSup_append F x⟩

end TAOCP.S3_3_1.Ex11
