/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_2

/-!
# Exercise 5.1.2-18 [M30]

The index of a permutation `a₁ a₂ ... a_n` is the sum of the places `j` with `a_j > a_(j+1)`. For the permutations of a set, the number with index `k` equals the number with `k` inversions. The same holds for the permutations of any multiset (MacMahon), and the statement says so. The places are numbered from `1` in the book, so the index below adds the place `i + 1` of the smaller entry of each descent, for the places numbered from `0`.

Kind: K3.
-/

namespace TAOCP.S5_1_2.Ex18

open TAOCP.S5_1_2 Finset

/-- The index of a word: the sum of the places `i + 1` with `w i > w (i + 1)`, the places numbered from `0`. -/
def maj {n m : ℕ} (w : Fin n → Fin m) : ℕ :=
  ∑ p ∈ univ.filter (fun p : Fin n × Fin n => (p.2 : ℕ) = p.1 + 1 ∧ w p.2 < w p.1), (p.2 : ℕ)

def statement : Prop :=
  ∀ (n m : ℕ) (c : Fin m → ℕ) (k : ℕ),
    #(univ.filter fun w : Fin n → Fin m => (∀ j, content w j = c j) ∧ inv w = k) =
      #(univ.filter fun w : Fin n → Fin m => (∀ j, content w j = c j) ∧ maj w = k)

end TAOCP.S5_1_2.Ex18
