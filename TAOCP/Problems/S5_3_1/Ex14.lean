/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_3_1

/-!
# Exercise 5.3.1-14 [M24]

Find a closed form for the sum `F n = ∑ k = 1..n, ⌈lg (3 k / 4)⌉`. With `j = ⌈lg (3 n / 4)⌉` the closed form is `n j + ⌊j / 2⌋ + 1 - ⌊2^(j + 2) / 3⌋`. The statement moves the last term to the left side, so that no subtraction occurs. The divisions on `ℕ` do not lose anything the book keeps: `(3 k + 3) / 4` is exactly `⌈3 k / 4⌉`, and the other two divisions are floors, as in the closed form.

Kind: K3.
-/

namespace TAOCP.S5_3_1.Ex14

open TAOCP.S5_3_1

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∑ k ∈ Finset.range n, Nat.clog 2 ((3 * (k + 1) + 3) / 4)) +
        2 ^ (Nat.clog 2 ((3 * n + 3) / 4) + 2) / 3 =
      n * Nat.clog 2 ((3 * n + 3) / 4) + Nat.clog 2 ((3 * n + 3) / 4) / 2 + 1

end TAOCP.S5_3_1.Ex14
