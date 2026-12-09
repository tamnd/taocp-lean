/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_4_4.Ex17
import TAOCP.V3.S5_4_4

namespace TAOCP.S5_4_4.Ex17

theorem solved : statement := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := TAOCP.S5_4_4.cdist_even_step (2 * n)
  simp only [TAOCP.S5_4_3.clev, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append]
  rw [h0, h1, h2, h3, h4]

end TAOCP.S5_4_4.Ex17
