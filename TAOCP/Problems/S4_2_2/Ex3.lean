/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_2

/-!
# Exercise 4.2.2-3 [M20]

Give eight-digit decimal floating point numbers `u`, `v`, `w` for which the rounded product is
not associative: `u ⊗ (v ⊗ w) ≠ (u ⊗ v) ⊗ w`, with no exponent overflow or underflow. The model
has unbounded exponents, so the last condition always holds.

Kind: K3.
-/

namespace TAOCP.S4_2_2.Ex3

open TAOCP.S4_2_1

def statement : Prop :=
  ∃ u v w : ℚ, IsFP 10 8 u ∧ IsFP 10 8 v ∧ IsFP 10 8 w ∧
    fmul 10 8 u (fmul 10 8 v w) ≠ fmul 10 8 (fmul 10 8 u v) w

end TAOCP.S4_2_2.Ex3
