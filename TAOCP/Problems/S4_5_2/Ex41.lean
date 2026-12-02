/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.2-41 [M22]

Find a simple formula for `gcd(10 ^ m - 1, 10 ^ n - 1)` for `m` and `n` natural numbers. The statement says that it is `10 ^ gcd(m, n) - 1`. The subtraction is on `ℕ`, and no truncation occurs, because `10 ^ k ≥ 1` for every `k`.

Kind: K3.
-/

namespace TAOCP.S4_5_2.Ex41

def statement : Prop :=
  ∀ m n : ℕ, Nat.gcd (10 ^ m - 1) (10 ^ n - 1) = 10 ^ Nat.gcd m n - 1

end TAOCP.S4_5_2.Ex41
