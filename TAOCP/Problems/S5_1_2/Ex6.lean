/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_2

/-!
# Exercise 5.1.2-6 [M15]

Count the strings with exactly `m` letters `a`, `n` letters `b` and no other letters, in which exactly `k` of the letters `a` are immediately preceded by a letter `b`. The answer is `C(m, k) C(n, k)`, and the statement says so. The letter `a` is `0` and the letter `b` is `1`, so a string is a word `Fin (m + n) → Fin 2`, and a place `i + 1` holds an `a` preceded by a `b` when the places `i` and `i + 1` hold `1` and `0`.

Kind: K3.
-/

namespace TAOCP.S5_1_2.Ex6

open TAOCP.S5_1_2 Finset

def statement : Prop :=
  ∀ m n k : ℕ,
    #(univ.filter fun w : Fin (m + n) → Fin 2 =>
        content w 0 = m ∧ content w 1 = n ∧
          #(univ.filter fun p : Fin (m + n) × Fin (m + n) =>
              (p.2 : ℕ) = p.1 + 1 ∧ w p.1 = 1 ∧ w p.2 = 0) = k) =
      m.choose k * n.choose k

end TAOCP.S5_1_2.Ex6
