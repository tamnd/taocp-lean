/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S3_4_1.Ex8

namespace TAOCP.S3_4_1.Ex8

theorem solved : statement := fun k hk P =>
  ⟨fun j => (j + P j) / k, fun u => TAOCP.S3_4_1.alias_test_iff hk P u⟩

end TAOCP.S3_4_1.Ex8
