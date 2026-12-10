/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_4

/-!
# Exercise 4.5.4-24 [M25]

Adleman's derandomization. Say that an odd `n > 1` passes the test with base
`x` when `x mod n = 0` or Algorithm P on `n` with base `x mod n` answers
"probably prime". Prove that for every `N` there are positive numbers
`x_1, ..., x_m ≤ N` with `m ≤ ⌊lg N⌋` such that an odd `n` with `1 < n ≤ N`
is prime exactly when it passes the tests with all of these bases.

Kind: K1.
-/

namespace TAOCP.S4_5_4.Ex24

open TAOCP.S4_5_4

def statement : Prop :=
  ∀ N : ℕ, ∃ xs : List ℕ, xs.length ≤ Nat.log 2 N ∧ (∀ x ∈ xs, 0 < x ∧ x ≤ N) ∧
    ∀ n : ℕ, Odd n → 1 < n → n ≤ N →
      (n.Prime ↔ ∀ x ∈ xs, x % n = 0 ∨ algP n (x % n) = true)

end TAOCP.S4_5_4.Ex24
