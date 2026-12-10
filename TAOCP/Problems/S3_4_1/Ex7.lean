/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_4_1

/-!
# Exercise 3.4.1-7 [26]

There are `w j` cubes of colour `j` for `k` colours, and `k` boxes that hold `n` cubes each, with
`∑ w j = k n`. Show that the cubes can be packed so that box `j` holds cubes of at most two
colours, one of them colour `j`, and use this to build the tables `P` and `Y` of Walker's alias
method (3). The first part says that box `i` can take `a i ≤ n` cubes of its own colour and
`n - a i` cubes of colour `y i`, using up every colour exactly. The second part says that every
probability distribution on `k` values has tables `P` with entries in `[0, 1]` and `Y` for which
the alias method gives each value its probability (`TAOCP.S3_4_1.aliasProb`).

Kind: K1.
-/

namespace TAOCP.S3_4_1.Ex7

def statement : Prop :=
  (∀ (k n : ℕ) (w : Fin k → ℕ), ∑ i, w i = k * n →
    ∃ (a : Fin k → ℕ) (y : Fin k → Fin k), (∀ i, a i ≤ n) ∧
      -- `a i ≤ n`, so `n - a i` does not truncate
      ∀ j, a j + ∑ i ∈ Finset.univ.filter (fun i => y i = j), (n - a i) = w j) ∧
  ∀ k : ℕ, 0 < k → ∀ p : Fin k → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    ∃ (P : Fin k → ℝ) (Y : Fin k → Fin k), (∀ i, 0 ≤ P i ∧ P i ≤ 1) ∧
      ∀ j, aliasProb P Y j = p j

end TAOCP.S3_4_1.Ex7
