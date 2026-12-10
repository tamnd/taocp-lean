/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_4

/-!
# Exercise 3.3.4-15 [M20]

Let `U` be a nonzero integer vector that solves (15). Count the hyperplanes `U · X = k`,
`k ∈ ℤ`, that meet the half-open unit cube `0 ≤ x_j < 1`. With `P` the sum of the positive
entries of `U` and `Q` the sum of the absolute values of the negative ones, the count is
`P + Q - 1` when `P > 0` and `Q > 0`, and `P + Q` otherwise.

Kind: K3.
-/

namespace TAOCP.S3_3_4.Ex15

open TAOCP.S3_3_4

/-- `P + Q - 1` if `U` has entries of both signs, `P + Q` otherwise. -/
def answer {t : ℕ} (u : Fin t → ℤ) : ℤ :=
  let P := ∑ j, max (u j) 0
  let Q := ∑ j, max (-u j) 0
  if 0 < P ∧ 0 < Q then P + Q - 1 else P + Q

def statement : Prop :=
  ∀ (m a : ℤ) (t : ℕ) (u : Fin t → ℤ), u ∈ Dual m a t → u ≠ 0 →
    (Set.ncard {k : ℤ | ∃ x : Fin t → ℝ, (∀ j, 0 ≤ x j ∧ x j < 1) ∧
      ∑ j, (u j : ℝ) * x j = k} : ℤ) = answer u

end TAOCP.S3_3_4.Ex15
