/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_3

/-!
# Exercise 3.2.1.3-5 [M20]

Let `m = p₁ ^ e₁ ⋯ p_t ^ e_t` and `a = 1 + k p₁ ^ f₁ ⋯ p_t ^ f_t`, where `k` is prime to `m` and each `f_i ≥ 1` (this is what the conditions of Theorem 3.2.1.2A give for the primes). Show that the potency is `max ⌈e_i / f_i⌉`. The statement takes the exponents as a function `f` on the primes of `m`, and the maximum as a supremum over `m.primeFactors`, which is `0` for `m = 1`.

Kind: K1.
-/

namespace TAOCP.S3_2_1_3.Ex5

def statement : Prop :=
  ∀ (m k : ℕ) (f : ℕ → ℕ), 0 < m → (∀ p ∈ m.primeFactors, 1 ≤ f p) → Nat.Coprime k m →
    potency m (1 + k * ∏ p ∈ m.primeFactors, p ^ f p) =
      m.primeFactors.sup (fun p => ⌈(m.factorization p : ℚ) / (f p : ℚ)⌉₊)

end TAOCP.S3_2_1_3.Ex5
