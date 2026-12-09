/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.2-4 [HM28]

Let `a_{np}` count the monic irreducible polynomials of degree `n` modulo a prime `p`. Find a
formula for the generating function `G_p(z) = ∑ a_{np} z^n`, and find the limit of
`a_{np} / p ^ n` as `p` tends to infinity.

The generating function `G_p(z) = ∑_{k ≥ 1} (μ(k) / k) ln (1 / (1 - p z ^ k))` is the same
statement as the formula for its coefficients, `n a_{np} = ∑_{d e = n} μ(d) p ^ e` for `n ≥ 1`,
and the coefficient form is what is stated here. The limit is `1 / n`, stated with an explicit
`ε` along the primes.

Kind: K3.
-/

namespace TAOCP.S4_6_2.Ex4

open Polynomial

/-- The number of monic irreducible polynomials of degree `n` over `ZMod p`. -/
noncomputable def a (n p : ℕ) : ℕ :=
  Nat.card {f : (ZMod p)[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = n}

def statement : Prop :=
  (∀ p n : ℕ, p.Prime → 0 < n →
    (n * a n p : ℤ) =
      ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * (p : ℤ) ^ x.2) ∧
  (∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    |(a n p : ℝ) / (p : ℝ) ^ n - 1 / (n : ℝ)| < ε)

end TAOCP.S4_6_2.Ex4
