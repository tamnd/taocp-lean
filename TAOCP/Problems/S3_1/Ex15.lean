/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_1

/-!
# Exercise 3.1-15 [M15]

With `f` chosen as in exercise 11, find the probability that no final cycle has length 1, for any
start. The answer is `(1 - 1/m) ^ m`, which tends to `e⁻¹`.

Kind: K3.
-/

namespace TAOCP.S3_1.Ex15

open Filter Topology

def statement : Prop :=
  (∀ m : ℕ, 0 < m →
      (Nat.card {g : Fin m → Fin m // ∀ x, lam g x ≠ 1} : ℝ) / (m : ℝ) ^ m =
        (1 - 1 / (m : ℝ)) ^ m) ∧
    Tendsto (fun m : ℕ => (Nat.card {g : Fin m → Fin m // ∀ x, lam g x ≠ 1} : ℝ) / (m : ℝ) ^ m)
      atTop (𝓝 (Real.exp (-1)))

end TAOCP.S3_1.Ex15
