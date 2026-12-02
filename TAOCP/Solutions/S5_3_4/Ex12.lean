/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_3_4.Ex12

namespace TAOCP.S5_3_4.Ex12

theorem solved : statement := by
  intro h
  have hx : Bitonic 4 (fun i => if i = 0 then 0 else 1) := by
    refine ⟨0, by norm_num, ?_, ?_⟩
    · intro i j hij hj
      have : j = 0 := by omega
      have : i = 0 := by omega
      subst_vars; simp
    · intro i j _ hij hj
      simp only
      split_ifs <;> omega
  have hy : Bitonic 4 (fun i => if i = 3 then 0 else 1) := by
    refine ⟨3, by norm_num, ?_, ?_⟩
    · intro i j hij hj
      simp only
      split_ifs <;> omega
    · intro i j hi hij hj
      have : i = 3 := by omega
      have : j = 3 := by omega
      subst_vars; simp
  obtain ⟨_, k, hk, h1, h2⟩ := h 4 _ _ hx hy
  by_cases hk2 : k ≤ 2
  · have := h2 2 3 (by omega) (by omega) (by omega)
    simp at this
  · have := h1 0 1 (by omega) (by omega)
    simp at this

end TAOCP.S5_3_4.Ex12
