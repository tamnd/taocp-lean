/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_1.Ex8

namespace TAOCP.S4_2_1.Ex8

theorem solved : statement :=
  ⟨⟨(6, 12345679 / 10 ^ 8), (6, -12345678 / 10 ^ 8),
      ⟨by norm_num, by norm_num,
        normalized_of_mul (by norm_num) (by norm_num) 12345679 (by norm_num) (by decide)
          (by decide)⟩,
      ⟨by norm_num, by norm_num,
        normalized_of_mul (by norm_num) (by norm_num) (-12345678) (by norm_num) (by decide)
          (by decide)⟩,
      by decide +kernel, by decide +kernel⟩,
    ⟨(99, 87654321 / 10 ^ 8), (99, 87654321 / 10 ^ 8),
      ⟨by norm_num, by norm_num,
        normalized_of_mul (by norm_num) (by norm_num) 87654321 (by norm_num) (by decide)
          (by decide)⟩,
      ⟨by norm_num, by norm_num,
        normalized_of_mul (by norm_num) (by norm_num) 87654321 (by norm_num) (by decide)
          (by decide)⟩,
      by decide +kernel⟩⟩

end TAOCP.S4_2_1.Ex8
