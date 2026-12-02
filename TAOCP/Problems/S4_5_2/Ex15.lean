/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_2

/-!
# Exercise 4.5.2-15 [M21]

What are the cofactors that the extended Euclidean algorithm holds in its second triple when it stops? The algorithm is `TAOCP.S4_5_2.extLoop`, started on `u` and `v` with the divisor triple `(u, 1, 0)` and the dividend triple `(v, 0, 1)`. It stops with the divisor triple `(0, b1, b2)`. The statement says that `b1 = -d (v / g)` and `b2 = d (u / g)`, where `g = gcd(u, v)` and `d` is `1` or `-1`, for `u` and `v` not both zero. The sign `d` is the sign of the determinant of the last two cofactor pairs.

Kind: K3.
-/

namespace TAOCP.S4_5_2.Ex15

def statement : Prop :=
  ∀ u v : ℕ, (0 < u ∨ 0 < v) →
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      (extLoop u 1 0 v 0 1).2.2.1 = -d * ((v / Nat.gcd u v : ℕ) : ℤ) ∧
      (extLoop u 1 0 v 0 1).2.2.2 = d * ((u / Nat.gcd u v : ℕ) : ℤ)

end TAOCP.S4_5_2.Ex15
