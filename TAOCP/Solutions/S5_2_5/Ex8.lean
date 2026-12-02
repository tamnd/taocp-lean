/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_2_5.Ex8

namespace TAOCP.S5_2_5.Ex8

theorem solved : statement := fun M q hM he l hk =>
  ⟨TAOCP.S5_2_5.radixSigned_sorted hM he q _ l hk, TAOCP.S5_2_5.radixOnes_sorted hM he q _ l hk⟩

end TAOCP.S5_2_5.Ex8
