/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-59 [M25]

A sequence `A_{nk}` has `A_{n0} = 1`, `A_{0k} = δ_{0k}` and `A_{nk} = A_{n-1,k} + A_{n-1,k-1} + C(n, k)` for `n, k ≥ 1`. Find `A_{nk}`. The answer is `(n + 1) C(n, k) - C(n, k + 1)`.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex59

/-- The value of `A_{nk}`. -/
def answer (n k : ℕ) : ℤ := (n + 1) * (n.choose k : ℤ) - (n.choose (k + 1) : ℤ)

def statement : Prop :=
  ∀ A : ℕ → ℕ → ℤ,
    (∀ n : ℕ, A n 0 = 1) → (∀ k : ℕ, A 0 k = if k = 0 then 1 else 0) →
    (∀ n k : ℕ, A (n + 1) (k + 1) = A n (k + 1) + A n k + ((n + 1).choose (k + 1) : ℤ)) →
    ∀ n k : ℕ, A n k = answer n k

end TAOCP.S1_2_6.Ex59
