/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_2

/-!
# Exercise 3.2.2-34 [M25]

Let `p` be prime. Prove that the inversive sequence `X_{n+1} = (a X_n⁻¹ + c) mod p` on
`{0, ..., p - 1, ∞}` (`invStep`, with `∞` coded as `p`) has period length `p + 1` exactly when
`f(x) = x^2 - c x - a` satisfies: `x^(p+1) mod f(x)` is a nonzero constant, and
`x^((p+1)/q) mod f(x)` has degree 1 for every prime `q` dividing `p + 1`, all computed with
polynomials over `ZMod p`. The division `(p + 1) / q` is exact because `q ∣ p + 1`.

Kind: K1.
-/

namespace TAOCP.S3_2_2.Ex34

open Polynomial

def statement : Prop :=
  ∀ p : ℕ, p.Prime → ∀ a c : ℕ, a < p → c < p →
    (period (fun n => (invStep p a c)^[n] 0) = p + 1 ↔
      (∃ r : ZMod p, r ≠ 0 ∧
        X ^ (p + 1) %ₘ (X ^ 2 - C (c : ZMod p) * X - C (a : ZMod p)) = C r) ∧
      ∀ q : ℕ, q.Prime → q ∣ p + 1 →
        (X ^ ((p + 1) / q) %ₘ (X ^ 2 - C (c : ZMod p) * X - C (a : ZMod p))).natDegree = 1)

end TAOCP.S3_2_2.Ex34
