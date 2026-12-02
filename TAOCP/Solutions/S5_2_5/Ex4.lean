/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_2_5.Ex4

namespace TAOCP.S5_2_5.Ex4

theorem solved : statement := fun M p hM l hk =>
  ⟨TAOCP.S5_2_5.stackRadix_perm hM _ l p true, TAOCP.S5_2_5.stackRadix_sorted hM p _ l hk⟩

end TAOCP.S5_2_5.Ex4
