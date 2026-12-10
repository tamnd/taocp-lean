/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_2.Ex9

namespace TAOCP.S4_2_2.Ex9

open TAOCP.S4_2_1

/-- With `ε₁ = ε₂ = 0.0001`, `u = (0, +.99999999)`, `v = (1, +.10000000)`,
`w = (1, +.10010000)`: `u` and `v` differ by `10⁻⁸`, `v` and `w` by `0.001`, but `u` and `w`
differ by more than `0.0002`, the bound of `u ≈ w` given by the smaller scale `1` of `u`. -/
theorem counterexample :
    Approx 10 0 (1 / 10000 : ℚ) (0, 99999999 / 10 ^ 8) (1, 1 / 10) ∧
      Approx 10 0 (1 / 10000 : ℚ) (1, 1 / 10) (1, 1001 / 10000) ∧
      ¬ Approx 10 0 (1 / 10000 + 1 / 10000 : ℚ) (0, 99999999 / 10 ^ 8) (1, 1001 / 10000) := by
  unfold Approx scale val
  decide +kernel

theorem solved : statement :=
  ⟨fun _ hb _ _ _ _ _ _ h1 h2 => Approx.trans_sim hb h1 h2,
    ⟨1 / 10000, 1 / 10000, (0, 99999999 / 10 ^ 8), (1, 1 / 10), (1, 1001 / 10000),
      by norm_num, by norm_num,
      normalized_of_mul (by norm_num) (by norm_num) 99999999 (by norm_num) (by norm_num)
        (by norm_num),
      normalized_of_mul (by norm_num) (by norm_num) 10000000 (by norm_num) (by norm_num)
        (by norm_num),
      normalized_of_mul (by norm_num) (by norm_num) 10010000 (by norm_num) (by norm_num)
        (by norm_num),
      counterexample⟩⟩

end TAOCP.S4_2_2.Ex9
