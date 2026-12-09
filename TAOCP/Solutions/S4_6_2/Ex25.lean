/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_2
import TAOCP.Problems.S4_6_2.Ex25

/-!
# Solution of Exercise 4.6.2-25

The product is checked by `ring`. The quadratic `x ^ 2 + x + 1` has no rational root, since
`4(x ^ 2 + x + 1) = (2x + 1) ^ 2 + 3 > 0`, so it is irreducible. The cubic `x ^ 3 - x + 2` is
monic with integer coefficients and is irreducible modulo `3` (checked in the kernel by the test
of exercise 16), so it is irreducible over `ℤ`, and by Gauss's lemma over `ℚ`.
-/

namespace TAOCP.S4_6_2.Ex25

open Polynomial TAOCP.S4_6_1 TAOCP.S4_6_2

theorem irreducible_quadratic : Irreducible (X ^ 2 + X + 1 : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc]
    have hd : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [hd]
    norm_num
  · intro x hx
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    nlinarith [sq_nonneg (2 * x + 1)]

theorem irreducible_cubic : Irreducible (X ^ 3 - X + 2 : ℚ[X]) := by
  have hmon : (X ^ 3 - X + 2 : ℤ[X]).Monic := by monicity!
  have hl : ofList ([2, -1, 0, 1] : List (ZMod 3)) = (X ^ 3 - X + 2 : ℤ[X]).map
      (Int.castRingHom (ZMod 3)) := by
    simp only [ofList, map_zero, map_one, map_neg, map_ofNat, Polynomial.map_add,
      Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_ofNat]
    ring
  have h3 : Irreducible (ofList ([2, -1, 0, 1] : List (ZMod 3))) :=
    irreducible_ofList_of_frobL _ 3 rfl (by decide) (by norm_num) (by decide +kernel)
      (by decide +kernel)
  rw [hl] at h3
  have hZ := hmon.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ h3
  have hQ := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).1 hZ
  simpa only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_ofNat] using hQ

theorem solved : statement := ⟨by ring, irreducible_quadratic, irreducible_cubic⟩

end TAOCP.S4_6_2.Ex25
