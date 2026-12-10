/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_4_1.Ex17

namespace TAOCP.S3_4_1.Ex17

theorem solved : statement := fun p hp0 hp1 =>
  ⟨fun x _ => TAOCP.S3_4_1.geom_cdf_Icc p ⌊x⌋₊, fun _ hz => TAOCP.S3_4_1.hasSum_geom_pgf hz,
    TAOCP.S3_4_1.hasSum_geom_mean hp0 hp1, TAOCP.S3_4_1.hasSum_geom_var hp0 hp1⟩

end TAOCP.S3_4_1.Ex17
