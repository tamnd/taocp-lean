/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_3_1

/-!
# Exercise 3.3.1-23 [M22]

(a) Suppose the maximum in the first formula (13) for `K_n^+` is attained at the index `j`, and `⌊n F(X_j)⌋ = k`. Show that `F(X_j)` is the largest of the values `F(X_i)` with `⌊n F(X_i)⌋ = k`. (b) Use this to compute `K_n^+` and `K_n^-` in `O(n)` steps without sorting. The statement is part (a), with `n = m + 1`, the sorted values `u i = F(X_i)` and the index `j` of the section file standing for `j + 1` of the book. Part (b) asks for an algorithm, and the handbook gives one.

Kind: K1.
-/

namespace TAOCP.S3_3_1.Ex23

def statement : Prop :=
  ∀ (m : ℕ) (u : Fin (m + 1) → ℝ), Monotone u → ∀ j : Fin (m + 1),
    ksPlusMax u = (((j : ℕ) : ℝ) + 1) / (m + 1) - u j →
    IsGreatest {v | ∃ i, ⌊(m + 1 : ℝ) * u i⌋ = ⌊(m + 1 : ℝ) * u j⌋ ∧ v = u i} (u j)

end TAOCP.S3_3_1.Ex23
