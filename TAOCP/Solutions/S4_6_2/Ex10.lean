/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_2
import TAOCP.Problems.S4_6_2.Ex10

/-!
# Solution of Exercise 4.6.2-10

The product is an identity over the integers up to a multiple of `2`. Each factor passes the
irreducibility test of exercise 16 (`irreducible_ofList_of_frobL`): the powers `x ^ (2 ^ k)`
modulo the factor are computed on coefficient lists in the kernel.
-/

namespace TAOCP.S4_6_2.Ex10

open Polynomial TAOCP.S4_6_1 TAOCP.S4_6_2

theorem solved : statement := by
  have hf : ofList ([1, 1, 1] : List (ZMod 2)) = X ^ 2 + X + 1 := by
    simp only [ofList, map_one]
    ring
  have hg : ofList ([1, 1, 0, 0, 1, 1, 1] : List (ZMod 2)) = X ^ 6 + X ^ 5 + X ^ 4 + X + 1 := by
    simp only [ofList, map_zero, map_one]
    ring
  refine ⟨?_, ?_, ?_⟩
  · linear_combination
      (-3 + 3 * X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 - X ^ 5 - X ^ 6 - X ^ 7 : (ZMod 2)[X]) * two_eq_zero
  · show Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])
    rw [← hf]
    exact irreducible_ofList_of_frobL _ 2 rfl (by decide) (by norm_num) (by decide +kernel)
      (by decide +kernel)
  · show Irreducible (X ^ 6 + X ^ 5 + X ^ 4 + X + 1 : (ZMod 2)[X])
    rw [← hg]
    exact irreducible_ofList_of_frobL _ 6 rfl (by decide) (by norm_num) (by decide +kernel)
      (by decide +kernel)

end TAOCP.S4_6_2.Ex10
