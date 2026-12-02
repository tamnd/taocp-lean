/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_3_4.Ex21

namespace TAOCP.S5_3_4.Ex21

open TAOCP.S5_3_4

theorem solved : statement := by
  intro h
  have h4 : Sorts 4 ([(0, 1)] ++ [(2, 3), (0, 2), (1, 3), (1, 2)] : Network) :=
    net4_sorts
  have hs : Sorts 4 ([(0, 1)] ++ (1, 2) :: [(2, 3), (0, 2), (1, 3), (1, 2)] : Network) :=
    h 4 [(0, 1)] [(2, 3), (0, 2), (1, 3), (1, 2)] (1, 2)
      (by intro c hc; simp at hc; rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide)
      h4 (by decide)
  have := hs (fun k => if k = 2 then 0 else 1) 0 1 (by norm_num) (by norm_num)
  revert this
  decide

end TAOCP.S5_3_4.Ex21
