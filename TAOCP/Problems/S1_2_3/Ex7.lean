/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-7 [HM23]

For an integer `c`, the sum of `a_j` over the `j` with `R(j)` is the sum of `a_(c-j)` over the `j` with `R(c-j)`, also for infinite sums. The statement uses `tsum` of Mathlib, which is 0 for a sum that does not converge, so the statement also says that the two sums converge together.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex7

def statement : Prop :=
  ∀ (R : ℤ → Prop) (a : ℤ → ℝ) (c : ℤ),
    (Summable (fun j : {j // R j} => a j) ↔ Summable (fun j : {j // R (c - j)} => a (c - j))) ∧
      ∑' j : {j // R j}, a j = ∑' j : {j // R (c - j)}, a (c - j)

end TAOCP.S1_2_3.Ex7
