/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_2.Ex1

namespace TAOCP.S4_3_2.Ex1

theorem solved : statement := by
  have key : ∀ n < 1000, n % 7 = 1 → n % 11 = 6 → n % 13 = 5 → n = 512 := by
    decide +kernel
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1, h7, h11, h13⟩
    lift u to ℕ using h0
    have := key u (by omega) (by omega) (by omega) (by omega)
    omega
  · rintro rfl
    norm_num

end TAOCP.S4_3_2.Ex1
