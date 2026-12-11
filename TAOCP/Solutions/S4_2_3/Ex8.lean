/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_3.Ex8

namespace TAOCP.S4_2_3.Ex8

theorem solved : statement := by
  intro b hb
  refine ⟨fun u v hu hv hne => ?_, fun u v _ _ hu hv => ?_⟩
  · have h := dadd_rel_err_guard (K := ℚ) (by omega) (by norm_num) hu hv hne
    convert h using 3
    norm_num
  · have h := dmul_rel_err_guard (b := b) (n := 5) (P := 8) (K := ℚ) (by omega) (by norm_num)
      (by norm_num) hu hv
    convert h using 4

end TAOCP.S4_2_3.Ex8
