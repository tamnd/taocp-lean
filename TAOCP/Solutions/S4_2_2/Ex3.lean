/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_2.Ex3

namespace TAOCP.S4_2_2.Ex3

open TAOCP.S4_2_1

/-- With `u = 1.4105718`, `v = 1.2996023`, `w = 1.3415285`, the two products are
`(u ⊗ v) ⊗ w = 2.4592664` and `u ⊗ (v ⊗ w) = 2.4592663`. -/
theorem fmul_example :
    fmul 10 8 (14105718 / 10 ^ 7 : ℚ) (fmul 10 8 (12996023 / 10 ^ 7) (13415285 / 10 ^ 7)) =
        24592663 / 10 ^ 7 ∧
      fmul 10 8 (fmul 10 8 (14105718 / 10 ^ 7 : ℚ) (12996023 / 10 ^ 7)) (13415285 / 10 ^ 7) =
        24592664 / 10 ^ 7 := by
  decide +kernel

theorem solved : statement := by
  refine ⟨14105718 / 10 ^ 7, 12996023 / 10 ^ 7, 13415285 / 10 ^ 7,
    ⟨14105718, -7, by norm_num, by norm_num⟩, ⟨12996023, -7, by norm_num, by norm_num⟩,
    ⟨13415285, -7, by norm_num, by norm_num⟩, ?_⟩
  rw [fmul_example.1, fmul_example.2]
  norm_num

end TAOCP.S4_2_2.Ex3
