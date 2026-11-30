/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-15 [HM15]

The permanent of a square matrix is its determinant expansion with every sign plus. Find the permanent of the `n` by `n` matrix with entry `i j` in row `i` and column `j`. The statement uses natural number entries and sums over all permutations of the columns.

Kind: K3.
-/

namespace TAOCP.S1_2_5.Ex15

/-- The permanent of a square matrix. -/
def permanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)

def answer (n : ℕ) : ℕ := (n.factorial) ^ 3

def statement : Prop :=
  ∀ n : ℕ, permanent (Matrix.of fun i j : Fin n => ((i : ℕ) + 1) * ((j : ℕ) + 1)) = answer n

end TAOCP.S1_2_5.Ex15
