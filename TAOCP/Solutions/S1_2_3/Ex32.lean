/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex32

/-! # Exercise 1.2.3-32: a solution -/

namespace TAOCP.S1_2_3.Ex32

/-- The solution of exercise 1.2.3-32. -/
theorem solved : statement := by
  intro R _ m n a
  have key : ∀ (g : ℕ → R) (n : ℕ), ∏ j ∈ Finset.Icc 1 n, g j = ∏ j : Fin n, g (j.val + 1) := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih, Fin.prod_univ_castSucc]
      simp
  have h := Finset.prod_univ_sum (fun _ : Fin n => Finset.Icc 1 m)
    (fun (j : Fin n) i => a i (j.val + 1))
  rw [← h]
  exact key (fun j => ∑ i ∈ Finset.Icc 1 m, a i j) n

end TAOCP.S1_2_3.Ex32
