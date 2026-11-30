/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-7 [12]

For a fixed positive integer `n`, which `k` makes `C(n, k)` largest? The answer is the set of the maximizing values: `⌊n / 2⌋` and `⌈n / 2⌉`, which is one value when `n` is even and two values when `n` is odd. The statement says that `k` gives a maximum of `C(n, j)` over all natural `j` exactly when `k` is in this set.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex7

/-- The maximizing values of `k`: `⌊n / 2⌋` and `⌈n / 2⌉ = (n + 1) / 2` in natural division. -/
def answer (n : ℕ) : Set ℕ := {n / 2, (n + 1) / 2}

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, (∀ j : ℕ, Nat.choose n j ≤ Nat.choose n k) ↔ k ∈ answer n

end TAOCP.S1_2_6.Ex7
