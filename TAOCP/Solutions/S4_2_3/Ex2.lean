/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_3.Ex2

namespace TAOCP.S4_2_3.Ex2

theorem solved : statement := by
  intro b hb u v γ hu hv hγ0 hγ
  refine dmul_garbage (by omega) (by norm_num) (Nat.zero_le 1) (by norm_num) hu hv hγ0 ?_
  convert hγ using 2
  push_cast
  ring

end TAOCP.S4_2_3.Ex2
