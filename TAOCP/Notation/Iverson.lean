/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs

/-!
# The Iverson bracket

The book writes `[P]` for the number that is 1 when the statement `P` is true and 0 when it is false (Section 1.2.3). This file defines it as `TAOCP.iverson` for a decidable `P`, with values in any type that has a zero and a one.
-/

namespace TAOCP

variable {R : Type*} [Zero R] [One R]

/-- The Iverson bracket `[P]` of Section 1.2.3. -/
def iverson (P : Prop) [Decidable P] : R := if P then 1 else 0

@[simp]
theorem iverson_true {P : Prop} [Decidable P] (h : P) : (iverson P : R) = 1 := by
  simp [iverson, h]

@[simp]
theorem iverson_false {P : Prop} [Decidable P] (h : ¬P) : (iverson P : R) = 0 := by
  simp [iverson, h]

theorem iverson_mul_iverson {S : Type*} [MulZeroOneClass S] (P Q : Prop) [Decidable P]
    [Decidable Q] : (iverson P : S) * iverson Q = iverson (P ∧ Q) := by
  unfold iverson
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

end TAOCP
