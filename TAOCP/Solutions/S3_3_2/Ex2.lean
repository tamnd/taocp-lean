/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_3_2.Ex2

namespace TAOCP.S3_3_2.Ex2

theorem solved : statement := fun _ _ _ _ _ =>
  ⟨fun c => card_blocks_eq c, fun j x => card_block_eq j x⟩

end TAOCP.S3_3_2.Ex2
