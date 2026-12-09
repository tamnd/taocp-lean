/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_2

/-!
# Exercise 3.3.2-18 [M20]

(a) Show that for `n = 2` the serial correlation coefficient (23) is `-1` whenever its denominator is not zero. (b) Show that for `n = 3` it is `-1/2`. (c) Show that the denominator of (23) is zero exactly when `U_0 = U_1 = ... = U_{n-1}`. Here `serialCorr U` is (23) for real numbers `U_0, ..., U_{n-1}`, with `U_0` following `U_{n-1}`, and `serialDen U` is its denominator.

Kind: K3.
-/

namespace TAOCP.S3_3_2.Ex18

def statement : Prop :=
  (∀ U : Fin 2 → ℝ, serialDen U ≠ 0 → serialCorr U = -1) ∧
  (∀ U : Fin 3 → ℝ, serialDen U ≠ 0 → serialCorr U = -1 / 2) ∧
  ∀ (n : ℕ) (U : Fin n → ℝ), serialDen U = 0 ↔ ∀ j k, U j = U k

end TAOCP.S3_3_2.Ex18
