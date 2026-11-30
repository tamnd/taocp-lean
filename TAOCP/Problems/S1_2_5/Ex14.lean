/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-14 [M28]

Stickelberger's theorem. For a prime `p` and a positive integer `n` with `p`-ary digits `a_k, ..., a_0`, let `μ` be the multiplicity of `p` in `n!`. Then `n! / p^μ ≡ (-1)^μ a_0! a_1! ... a_k!` modulo `p`. The division on `ℕ` is exact, because `p^μ` divides `n!`.

Kind: K1.
-/

namespace TAOCP.S1_2_5.Ex14

def statement : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (k : ℕ) (a : ℕ → ℕ), (∀ i, a i < p) →
    ∀ n : ℕ, 0 < n → n = ∑ i ∈ Finset.range (k + 1), a i * p ^ i →
      (((n.factorial / p ^ padicValNat p n.factorial : ℕ) : ℤ)) ≡
        (-1) ^ padicValNat p n.factorial * ∏ i ∈ Finset.range (k + 1), ((a i).factorial : ℤ) [ZMOD p]

end TAOCP.S1_2_5.Ex14
