/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_2_1.Ex2

namespace TAOCP.S5_2_1.Ex2

theorem solved : statement := by
  intro l
  exact ⟨⟨TAOCP.S5_2_1.isort_sorted _ l, TAOCP.S5_2_1.isort_perm _ l⟩,
    List.pairwise_insertionSort _ l, List.perm_insertionSort _ l⟩

end TAOCP.S5_2_1.Ex2
