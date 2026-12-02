/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.3.3-6 [M23]

The modular method uses the six exponents `6q - 1, 6q + 1, 6q + 2, 6q + 3, 6q + 5, 6q + 7`, where `q = q_k` and `2 q_k = 3^k + 1` (this is the solution of `q_0 = 1`, `q_(k+1) = 3 q_k - 1`). The statement says that the six numbers are relatively prime in pairs. The subtraction `6q - 1` does not truncate, because `2 q = 3^k + 1 ≥ 2` gives `q ≥ 1`.

Kind: K1.
-/

namespace TAOCP.S4_3_3.Ex6

def statement : Prop :=
  ∀ k q : ℕ, 2 * q = 3 ^ k + 1 →
    List.Pairwise Nat.Coprime [6 * q - 1, 6 * q + 1, 6 * q + 2, 6 * q + 3, 6 * q + 5, 6 * q + 7]

end TAOCP.S4_3_3.Ex6
