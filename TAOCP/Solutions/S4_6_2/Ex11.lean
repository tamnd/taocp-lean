/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_2
import TAOCP.Problems.S4_6_2.Ex11

/-!
# Solution of Exercise 4.6.2-11

The product is an identity over the integers up to a multiple of `5`. The factors of degrees `2`
and `5` pass the irreducibility test of exercise 16 (`irreducible_ofList_of_frobL`), with the
powers `x ^ (5 ^ k)` modulo each factor computed on coefficient lists in the kernel.
-/

namespace TAOCP.S4_6_2.Ex11

open Polynomial TAOCP.S4_6_1 TAOCP.S4_6_2

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem five_eq_zero : (5 : (ZMod 5)[X]) = 0 := by
  have := CharP.cast_eq_zero (ZMod 5)[X] 5
  exact_mod_cast this

theorem solved : statement := by
  have hf : ofList ([4, 3, 1] : List (ZMod 5)) = X ^ 2 + 3 * X + 4 := by
    simp only [ofList, map_one, map_ofNat]
    ring
  have hg : ofList ([3, 1, 4, 1, 2, 1] : List (ZMod 5)) =
      X ^ 5 + 2 * X ^ 4 + X ^ 3 + 4 * X ^ 2 + X + 3 := by
    simp only [ofList, map_one, map_ofNat]
    ring
  refine ⟨?_, irreducible_X, ?_, ?_⟩
  · linear_combination
      (-1 - 2 * X - X ^ 2 - 5 * X ^ 3 - 4 * X ^ 4 - 3 * X ^ 5 - 2 * X ^ 6 - X ^ 7 : (ZMod 5)[X]) *
        five_eq_zero
  · show Irreducible (X ^ 2 + 3 * X + 4 : (ZMod 5)[X])
    rw [← hf]
    exact irreducible_ofList_of_frobL _ 2 rfl (by decide) (by norm_num) (by decide +kernel)
      (by decide +kernel)
  · show Irreducible (X ^ 5 + 2 * X ^ 4 + X ^ 3 + 4 * X ^ 2 + X + 3 : (ZMod 5)[X])
    rw [← hg]
    exact irreducible_ofList_of_frobL _ 5 rfl (by decide) (by norm_num) (by decide +kernel)
      (by decide +kernel)

end TAOCP.S4_6_2.Ex11
