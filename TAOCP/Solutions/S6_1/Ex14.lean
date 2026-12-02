/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_1.Ex14

namespace TAOCP.S6_1.Ex14

theorem solved : statement := by
  intro n x y
  exact ⟨⟨TAOCP.S6_1.exists_monovary_perm x y, fun a h σ => TAOCP.S6_1.sum_mul_comp_perm_le x y a h σ⟩,
    ⟨TAOCP.S6_1.exists_antivary_perm x y, fun a h σ => TAOCP.S6_1.sum_mul_le_comp_perm x y a h σ⟩⟩

end TAOCP.S6_1.Ex14
