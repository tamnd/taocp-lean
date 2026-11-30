/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-5 [HM20]

Rule (a), the distributive law, holds for infinite sums that converge. The index sets are sets of integers. The statement uses the convergence of Mathlib, `Summable`, which for real numbers is absolute convergence.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex5

def statement : Prop :=
  ∀ (R S : Set ℤ) (a b : ℤ → ℝ), Summable (fun i : R => a i) → Summable (fun j : S => b j) →
    (∑' i : R, a i) * (∑' j : S, b j) = ∑' i : R, ∑' j : S, a i * b j

end TAOCP.S1_2_3.Ex5
