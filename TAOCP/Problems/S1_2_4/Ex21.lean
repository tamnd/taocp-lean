/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-21 [M22]

The fundamental theorem of arithmetic: every integer `n > 1` is a product `p₁ p₂ ... p_k` of primes with `p₁ ≤ p₂ ≤ ... ≤ p_k` in exactly one way. The exercise asks for a proof with Law B and exercise 1.2.1-5. The statement writes the product as a list in nondecreasing order.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex21

def statement : Prop :=
  ∀ n : ℕ, 1 < n → ∃! l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.Pairwise (· ≤ ·) ∧ l.prod = n

end TAOCP.S1_2_4.Ex21
