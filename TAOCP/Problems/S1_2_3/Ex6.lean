/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.3-6 [HM20]

Rule (d), Eq. (11), holds for infinite sums when three of the four sums converge. The index sets are sets of integers, and the convergence is `Summable` of Mathlib.

Kind: K1.
-/

namespace TAOCP.S1_2_3.Ex6

def statement : Prop :=
  ∀ (R S : Set ℤ) (a : ℤ → ℝ),
    let s₁ := Summable (fun j : R => a j)
    let s₂ := Summable (fun j : S => a j)
    let s₃ := Summable (fun j : (R ∪ S : Set ℤ) => a j)
    let s₄ := Summable (fun j : (R ∩ S : Set ℤ) => a j)
    (s₁ ∧ s₂ ∧ s₃) ∨ (s₁ ∧ s₂ ∧ s₄) ∨ (s₁ ∧ s₃ ∧ s₄) ∨ (s₂ ∧ s₃ ∧ s₄) →
      (∑' j : R, a j) + (∑' j : S, a j) = (∑' j : (R ∪ S : Set ℤ), a j) + (∑' j : (R ∩ S : Set ℤ), a j)

end TAOCP.S1_2_3.Ex6
