/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 5.3.2-15 [12]

Step H1 of the binary merging algorithm needs `⌊lg (n / m)⌋` for `n ≥ m`. Explain how to get it without a division or a logarithm. The answer is to double `m` until it exceeds `n`: the number of doublings is `⌊lg (n / m)⌋ + 1`. The statement says that for `1 ≤ m ≤ n` the least `k` with `n < m 2 ^ k` is `⌊lg ⌊n / m⌋⌋ + 1`, which equals `⌊lg (n / m)⌋ + 1` because the floor of a real quotient and the floor of the integer quotient have the same binary logarithm floor.

Kind: K1.
-/

namespace TAOCP.S5_3_2.Ex15

def statement : Prop :=
  ∀ m n : ℕ, 1 ≤ m → m ≤ n → IsLeast {k : ℕ | n < m * 2 ^ k} (Nat.log 2 (n / m) + 1)

end TAOCP.S5_3_2.Ex15
