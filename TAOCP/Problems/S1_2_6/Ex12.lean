/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-12 [M22]

For which positive integers `n` are all the nonzero entries of row `n` of Pascal's triangle odd? The answer is exactly the integers of the form `2 ^ m - 1`, written here as `n + 1 = 2 ^ m`. The nonzero entries of row `n` are `C(n, k)` for `0 ≤ k ≤ n`.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex12

def answer (n : ℕ) : Prop := ∃ m : ℕ, n + 1 = 2 ^ m

def statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((∀ k : ℕ, k ≤ n → Odd (Nat.choose n k)) ↔ answer n)

end TAOCP.S1_2_6.Ex12
