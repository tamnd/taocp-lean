/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_2

/-!
# Exercise 5.1.2-17 [M24]

Find the mean and the standard deviation of the number of inversions in a random permutation of a multiset with the letter counts `c₁, ..., c_m` and `n = c₁ + ... + c_m`. The mean is `(n² - ∑ c_j²) / 4`, and the variance is `(n² (2 n + 3) - ∑ c_j² (2 c_j + 3)) / 72`. The statement says so, as the sum and the sum of squares of the deviations over all the words with these letter counts, in `ℚ`.

Kind: K3.
-/

namespace TAOCP.S5_1_2.Ex17

open TAOCP.S5_1_2 Finset

def statement : Prop :=
  ∀ (n m : ℕ) (c : Fin m → ℕ), ∑ j, c j = n →
    (∑ w ∈ univ.filter (fun w : Fin n → Fin m => ∀ j, content w j = c j), (inv w : ℚ)) =
      #(univ.filter fun w : Fin n → Fin m => ∀ j, content w j = c j) *
        (((n : ℚ) ^ 2 - ∑ j, (c j : ℚ) ^ 2) / 4) ∧
    (∑ w ∈ univ.filter (fun w : Fin n → Fin m => ∀ j, content w j = c j),
        ((inv w : ℚ) - ((n : ℚ) ^ 2 - ∑ j, (c j : ℚ) ^ 2) / 4) ^ 2) =
      #(univ.filter fun w : Fin n → Fin m => ∀ j, content w j = c j) *
        (((n : ℚ) ^ 2 * (2 * n + 3) - ∑ j, (c j : ℚ) ^ 2 * (2 * c j + 3)) / 72)

end TAOCP.S5_1_2.Ex17
