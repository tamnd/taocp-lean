/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_4_1.Ex2

namespace TAOCP.S3_4_1.Ex2

theorem solved : statement := fun _ _ _ hm hk hr =>
  ⟨TAOCP.S3_4_1.card_floor_eq hm hk hr, TAOCP.S3_4_1.abs_floor_prob_sub_lt hm hk hr⟩

end TAOCP.S3_4_1.Ex2
