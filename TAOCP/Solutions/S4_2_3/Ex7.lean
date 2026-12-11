/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_3.Ex7

namespace TAOCP.S4_2_3.Ex7

theorem solved : statement := by
  intro b hb
  refine ⟨fun u v hu hv => dadd_rel_err (by omega) (by norm_num) hu hv,
    fun u v _ _ hu hv => ?_⟩
  have h := dmul_rel_err (b := b) (n := 5) (P := 8) (g := 0) (K := ℚ) (by omega) (by norm_num)
    (Nat.zero_le 1) (by norm_num) hu hv
  convert h using 4
  norm_num

end TAOCP.S4_2_3.Ex7
