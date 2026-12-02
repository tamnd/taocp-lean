/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_1
import TAOCP.Problems.S4_6_1.Ex2

/-!
# Solution of Exercise 4.6.1-2

Euclid's algorithm on lists, evaluated in the kernel, returns the coefficients of the claimed
polynomial. The general theorems `euclid_spec` and `dvd_euclid` then give the three claims.
-/

namespace TAOCP.S4_6_1.Ex2

open Polynomial TAOCP.S4_6_1

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem solved : statement := by
  have he : euclid ([2, 4, 3, 4, 4, 1, 3] : List (ZMod 7)) [3, 1, 4, 4, 3, 4, 2] = [6, 4, 3, 1] := by
    decide +kernel
  have hu : ofList ([2, 4, 3, 4, 4, 1, 3] : List (ZMod 7)) =
      3 * X ^ 6 + X ^ 5 + 4 * X ^ 4 + 4 * X ^ 3 + 3 * X ^ 2 + 4 * X + 2 := by
    simp only [ofList, map_one, map_ofNat]
    ring
  have hv : ofList ([3, 1, 4, 4, 3, 4, 2] : List (ZMod 7)) =
      2 * X ^ 6 + 4 * X ^ 5 + 3 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 + X + 3 := by
    simp only [ofList, map_one, map_ofNat]
    ring
  have hg : ofList ([6, 4, 3, 1] : List (ZMod 7)) = X ^ 3 + 3 * X ^ 2 + 4 * X + 6 := by
    simp only [ofList, map_one, map_ofNat]
    ring
  obtain ⟨h1, h2, -⟩ := euclid_spec ([2, 4, 3, 4, 4, 1, 3] : List (ZMod 7)) [3, 1, 4, 4, 3, 4, 2]
  rw [he, hg, hu] at h1
  rw [he, hg, hv] at h2
  refine ⟨h1, h2, fun d hd1 hd2 => ?_⟩
  have := dvd_euclid ([2, 4, 3, 4, 4, 1, 3] : List (ZMod 7)) [3, 1, 4, 4, 3, 4, 2] d
    (by rw [hu]; exact hd1) (by rw [hv]; exact hd2)
  rwa [he, hg] at this

end TAOCP.S4_6_1.Ex2
