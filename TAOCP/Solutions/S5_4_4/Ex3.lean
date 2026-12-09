/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_4_4.Ex3

namespace TAOCP.S5_4_4.Ex3

theorem solved : statement := by
  intro n hn os t' h h1 j hj
  have hf : TAOCP.S5_4_2.finalTape 5 n < 5 := by
    have := TAOCP.S5_4_2.finalTape_le 5 n
    have := (TAOCP.S5_4_4.finalTape_five n).not.2 hn
    omega
  exact TAOCP.S5_4_4.rb_final (by norm_num) hf h h1 j hj

end TAOCP.S5_4_4.Ex3
