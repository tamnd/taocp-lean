/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_1.Ex9

namespace TAOCP.S4_2_1.Ex9

theorem rep (m : ℤ) (e : ℤ) (h0 : 0 < m) (h1 : (10 : ℤ) ^ 7 ≤ m) (h2 : m < 10 ^ 8)
    (he1 : -50 ≤ e) (he2 : e < 50) : Rep ((m : ℚ) / 10 ^ 8 * 10 ^ e) := by
  refine ⟨by positivity, e, (m : ℚ) / 10 ^ 8, he1, he2, ?_, rfl⟩
  have h := normalized_of_int (K := ℚ) (b := 10) (p := 8) (by norm_num) (by norm_num) m
    (by rw [abs_of_pos h0]; exact_mod_cast h1) (by rw [abs_of_pos h0]; exact_mod_cast h2)
  simpa using h

theorem solved : statement := by
  refine ⟨1 / 10 ^ 51, 2 / 10 ^ 42, 1 / 10 ^ 51, 8 / 10 ^ 42, 10 ^ 10, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert rep (10 ^ 7) (-50) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) using 1
    norm_num
  · convert rep (2 * 10 ^ 7) (-41) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) using 1
    norm_num
  · convert rep (10 ^ 7) (-50) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) using 1
    norm_num
  · convert rep (8 * 10 ^ 7) (-41) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) using 1
    norm_num
  · convert rep (10 ^ 7) 11 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      using 1
    norm_num
  · decide +kernel
  · decide +kernel

end TAOCP.S4_2_1.Ex9
