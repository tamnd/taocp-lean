/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-12 [M22]

Let `p` be a prime and write `n = a_k p^k + ... + a_1 p + a_0` with digits `a_i` in `{0, ..., p-1}`. Express the multiplicity `μ` of `p` in `n!` (Eq. (8)) by a simple formula in `n`, `p` and the `a_i`. The answer takes the digit sum `a_0 + ... + a_k` as its third argument. The statement says that `μ` is the value of the formula.

Kind: K3.
-/

namespace TAOCP.S1_2_5.Ex12

def answer (p n : ℕ) (digitSum : ℚ) : ℚ :=
  ((n : ℚ) - digitSum) / ((p : ℚ) - 1)

def statement : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (k : ℕ) (a : ℕ → ℕ), (∀ i, a i < p) →
    ∀ n : ℕ, n = ∑ i ∈ Finset.range (k + 1), a i * p ^ i →
      (padicValNat p n.factorial : ℚ) = answer p n (∑ i ∈ Finset.range (k + 1), (a i : ℚ))

end TAOCP.S1_2_5.Ex12
