/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.2-8 [25]

Let `m` be a positive integer. Show that every positive real number `u` has exactly one positive `m`th root. The exercise asks for a proof that builds the decimal digits of the root one by one. The statement is the existence and the uniqueness of the root. The construction is the method of proof, and the handbook gives it.

Kind: K1.
-/

namespace TAOCP.S1_2_2.Ex8

def statement : Prop :=
  ∀ m : ℕ, 0 < m → ∀ u : ℝ, 0 < u → ∃! r : ℝ, 0 < r ∧ r ^ m = u

end TAOCP.S1_2_2.Ex8
