/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex7

/-! # Exercise 1.2.3-7: a solution -/

namespace TAOCP.S1_2_3.Ex7

/-- The solution of exercise 1.2.3-7. -/
theorem solved : statement := by
  intro R a c
  let e : {j // R (c - j)} ≃ {j // R j} :=
    Equiv.subtypeEquiv (Equiv.subLeft c) (fun j => Iff.rfl)
  have hf : (fun j : {j // R j} => a j) ∘ e = fun j : {j // R (c - j)} => a (c - j) := rfl
  refine ⟨?_, ?_⟩
  · rw [← hf, e.summable_iff]
  · rw [← hf]
    exact (e.tsum_eq (fun j : {j // R j} => a j)).symm

end TAOCP.S1_2_3.Ex7
