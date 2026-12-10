/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_2

/-!
# Exercise 4.2.2-7 [M21]

Write `u⊗²` for `u ⊗ u`. Give binary floating point numbers `u` and `v`, of some precision `p`,
with `(u ⊕ v)⊗² > 2 (u⊗² + v⊗²)`.

Kind: K3.
-/

namespace TAOCP.S4_2_2.Ex7

open TAOCP.S4_2_1

def statement : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ ∃ u v : ℚ, IsFP 2 p u ∧ IsFP 2 p v ∧
    2 * (fmul 2 p u u + fmul 2 p v v) < fmul 2 p (fadd 2 p u v) (fadd 2 p u v)

end TAOCP.S4_2_2.Ex7
