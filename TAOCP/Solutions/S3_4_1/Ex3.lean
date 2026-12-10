/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_4_1.Ex3

namespace TAOCP.S3_4_1.Ex3

theorem solved : statement :=
  ⟨fun _ _ _ hk hr => TAOCP.S3_4_1.card_mod_eq hk hr,
    fun _ _ _ hk hr => TAOCP.S3_4_1.card_mod_mul hk hr,
    fun _ _ _ _ hm => TAOCP.S3_4_1.lcg_mod_two_period hm⟩

end TAOCP.S3_4_1.Ex3
