/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-54 [M21]

Consider Pascal's triangle as a matrix. What is its inverse? The answer is the matrix with entries `(-1) ^ (i + j) C(i, j)`. The statement is for every finite section of size `N`, a lower triangular matrix, so the inverse of a section is the section of the inverse.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex54

/-- Pascal's triangle as a matrix with rows and columns `0, ..., N - 1`. -/
def pascal (N : ℕ) : Matrix (Fin N) (Fin N) ℤ := fun i j => ((i : ℕ).choose j : ℤ)

/-- The inverse: the signed Pascal matrix. -/
def answer (N : ℕ) : Matrix (Fin N) (Fin N) ℤ := fun i j => (-1) ^ ((i : ℕ) + j) * ((i : ℕ).choose j : ℤ)

def statement : Prop :=
  ∀ N : ℕ, pascal N * answer N = 1 ∧ answer N * pascal N = 1

end TAOCP.S1_2_6.Ex54
