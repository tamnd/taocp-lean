/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.2-42 [M30]

Evaluate the determinant of the `n` by `n` matrix whose entry in row `i` and column `j` is `gcd(i, j)`, for `1 ≤ i, j ≤ n`. The statement says that it is the product of Euler's function `φ(k)` for `1 ≤ k ≤ n`. The rows and columns are numbered `0, ..., n - 1` in `Fin n` and the entry is `gcd(i + 1, j + 1)`.

Kind: K3.
-/

namespace TAOCP.S4_5_2.Ex42

def statement : Prop :=
  ∀ n : ℕ, (Matrix.of fun i j : Fin n => ((Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) : ℕ) : ℤ)).det =
    ∏ k ∈ Finset.Icc 1 n, (Nat.totient k : ℤ)

end TAOCP.S4_5_2.Ex42
