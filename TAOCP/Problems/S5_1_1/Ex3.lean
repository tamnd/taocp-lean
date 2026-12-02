/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_1

/-!
# Exercise 5.1.1-3 [18]

A permutation has the inversion table `b_1 ... b_n`. Which permutation has the table `(n - 1 - b_1) (n - 2 - b_2) ... (0 - b_n)`? The answer is the reflected permutation, which lists the entries in the opposite order. The statement numbers the places and the values from `0`, so the new table at the value `j` is `n - 1 - j - b_j`. The subtraction is in `ℤ`. It never goes below zero, because `b_j ≤ n - 1 - j`.

Kind: K3.
-/

namespace TAOCP.S5_1_1.Ex3

open TAOCP.S5_1_1

def statement : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin n),
    (invTable (σ * Fin.revPerm) j : ℤ) = (n : ℤ) - 1 - (j : ℕ) - invTable σ j

end TAOCP.S5_1_1.Ex3
