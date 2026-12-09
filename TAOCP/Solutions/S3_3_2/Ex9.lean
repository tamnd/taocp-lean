/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_2.Ex9

namespace TAOCP.S3_3_2.Ex9

theorem solved : statement := fun _ _ _ s v => ⟨card_stopsAt s v, card_short s (v + 1)⟩

end TAOCP.S3_3_2.Ex9
