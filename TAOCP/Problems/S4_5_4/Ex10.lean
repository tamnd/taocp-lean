/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.4-10 [M26]

Selfridge's test. Suppose that for each prime `p` dividing `n - 1` there is a
number `x_p` with `x_p^((n-1)/p) mod n ≠ 1` and `x_p^(n-1) mod n = 1`. Prove
that `n` is prime. The division `(n - 1)/p` is exact since `p` divides
`n - 1`. For `n ≤ 1` the subtraction gives `0`, every prime divides it, and
the hypothesis fails at `p = 2`, so the claim holds there too.

Kind: K1.
-/

namespace TAOCP.S4_5_4.Ex10

def statement : Prop :=
  ∀ n : ℕ, (∀ p, p.Prime → p ∣ n - 1 →
    ∃ x : ℕ, x ^ ((n - 1) / p) % n ≠ 1 ∧ x ^ (n - 1) % n = 1) → n.Prime

end TAOCP.S4_5_4.Ex10
