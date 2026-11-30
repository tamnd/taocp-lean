/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.1-8 [25]

(a) Nicomachus's theorem: the cube `n³` is the sum of the `n` consecutive odd numbers that start at `n² - n + 1`. Show it by induction. The statement uses `ℤ`, so `n² - n + 1` does not truncate.

(b) Use (a) to show that `1³ + 2³ + ... + n³ = (1 + 2 + ... + n)²`.

The statement of (b) is the identity alone. That (a) is the way to prove it is a matter for the solution.

Kind: K1 for each part.
-/

namespace TAOCP.S1_2_1.Ex8

namespace a

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range n, ((n : ℤ) ^ 2 - n + 1 + 2 * k) = (n : ℤ) ^ 3

end a

namespace b

def statement : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, k ^ 3 = (∑ k ∈ Finset.Icc 1 n, k) ^ 2

end b

end TAOCP.S1_2_1.Ex8
