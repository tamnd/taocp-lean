/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-18 [M33]

Selfridge's question: what is the highest power of 2 that divides the numerator of `1 + 1/3 + ... + 1/(2n - 1)`, for `n ≥ 1`? The numerator is that of the reduced fraction. The answer is `2^(2 v)`, where `2^v` is the highest power of 2 that divides `n`. The statement says that `answer n` divides the numerator and `2 * answer n` does not.

Kind: K3.
-/

namespace TAOCP.S1_2_7.Ex18

def answer (n : ℕ) : ℕ := 2 ^ (2 * padicValNat 2 n)

def statement : Prop :=
  ∀ n : ℕ, 0 < n →
    ((answer n : ℕ) : ℤ) ∣ (∑ k ∈ Finset.range n, 1 / (2 * (k : ℚ) + 1)).num ∧
      ¬ (2 * (answer n : ℤ)) ∣ (∑ k ∈ Finset.range n, 1 / (2 * (k : ℚ) + 1)).num

end TAOCP.S1_2_7.Ex18
