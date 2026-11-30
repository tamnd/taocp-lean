/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-8 [HM25]

Give infinite sums for which Eq. (7), the exchange of the order of summation, is false. The statement asks for a double sequence where every row and every column converges, the sums of the rows and the sums of the columns converge, and the two double sums are different.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex8

def statement : Prop :=
  ∃ a : ℕ → ℕ → ℝ, (∀ i, Summable (a i)) ∧ (∀ j, Summable (fun i => a i j)) ∧
    Summable (fun i => ∑' j, a i j) ∧ Summable (fun j => ∑' i, a i j) ∧
    ∑' i, ∑' j, a i j ≠ ∑' j, ∑' i, a i j

end TAOCP.S1_2_3.Ex8
