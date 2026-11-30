/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_3.Ex37

/-! # Exercise 1.2.3-37: a solution -/

namespace TAOCP.S1_2_3.Ex37

/-- The solution of exercise 1.2.3-37. -/
theorem solved : statement := by
  intro R _ n x
  have h1 : (Matrix.of fun i j : Fin n => x j ^ (i.val + 1)) =
      (Matrix.vandermonde x).transpose * Matrix.diagonal x := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.diagonal_apply, pow_succ, mul_comm]
  rw [h1, Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde, Matrix.det_diagonal, mul_comm]
  congr 1
  refine Finset.prod_comm' ?_
  intro i j
  simp [Finset.mem_Ioi]

end TAOCP.S1_2_3.Ex37
