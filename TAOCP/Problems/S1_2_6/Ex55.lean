/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-55 [M21]

Consider each of Stirling's triangles as a matrix and find its inverse. The answer is that the inverse of the matrix of `[n, k]` has entries `(-1) ^ (n + k) {n, k}`, and the inverse of the matrix of `{n, k}` has entries `(-1) ^ (n + k) [n, k]`. The statement is for every finite section of size `N`, since the matrices are lower triangular.

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex55

/-- The triangle of the first kind with rows and columns `0, ..., N - 1`. -/
def first (N : ℕ) : Matrix (Fin N) (Fin N) ℤ := fun i j => (stirling1 i j : ℤ)

/-- The triangle of the second kind with rows and columns `0, ..., N - 1`. -/
def second (N : ℕ) : Matrix (Fin N) (Fin N) ℤ := fun i j => (stirling2 i j : ℤ)

/-- The inverse of the first triangle. -/
def answerFirst (N : ℕ) : Matrix (Fin N) (Fin N) ℤ := fun i j => (-1) ^ ((i : ℕ) + j) * (stirling2 i j : ℤ)

/-- The inverse of the second triangle. -/
def answerSecond (N : ℕ) : Matrix (Fin N) (Fin N) ℤ := fun i j => (-1) ^ ((i : ℕ) + j) * (stirling1 i j : ℤ)

def statement : Prop :=
  ∀ N : ℕ,
    (first N * answerFirst N = 1 ∧ answerFirst N * first N = 1) ∧
      (second N * answerSecond N = 1 ∧ answerSecond N * second N = 1)

end TAOCP.S1_2_6.Ex55
