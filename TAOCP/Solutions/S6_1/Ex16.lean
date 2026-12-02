/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_1.Ex16

namespace TAOCP.S6_1.Ex16

theorem solved : statement := by
  intro l hl
  refine ⟨TAOCP.S6_1.exists_ratio_sorted l, fun l' hp hs l'' h2 => ?_⟩
  exact TAOCP.S6_1.testCost_le_of_perm l' (fun x hx => hl x (hp.mem_iff.1 hx)) hs l'' (h2.trans hp.symm)

end TAOCP.S6_1.Ex16
