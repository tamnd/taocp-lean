/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_10

/-!
# Exercise 1.2.10-18 [M28]

Suppose the entries `X[1], ..., X[n]` of Algorithm M contain exactly `k_1` ones, `k_2` twos, ..., `k_n` copies of `n`, in random order, where `k_1 + ... + k_n = n`. Find the generating function of `A`. Write `S_j = k_j + k_(j+1) + ... + k_n`. The generating function is the product over `j` from `n` down to `1` of `(k_j z + S_(j+1)) / S_j`, with `0/0 = 1`, divided by `z`. The statement says that `z` times the generating function is that product. The generating function is the sum of `z^A` over the distinct arrangements, divided by their number, and the statement clears that number. The arrangements are listed in the order of examination, as in `TAOCP.S1_2_10.changes`.

The printed answer ends with a factor `z` where the division by `z` belongs. With all `k_j = 1` it would not give Eq. (8).

Kind: K3.
-/

open Polynomial

namespace TAOCP.S1_2_10.Ex18

open TAOCP.S1_2_10

/-- The distinct arrangements of the entries, as lists. -/
noncomputable def arrangements (n : ℕ) (k : ℕ → ℕ) : Finset (List ℕ) :=
  ((∑ i ∈ Finset.Icc 1 n, Multiset.replicate (k i) i).toList.permutations).toFinset

/-- The factor of `j`: `(k_j z + S_(j+1)) / S_j`, or `1` when `S_j = 0`. -/
noncomputable def factor (n : ℕ) (k : ℕ → ℕ) (j : ℕ) : ℚ[X] :=
  if k j + ∑ i ∈ Finset.Ioc j n, k i = 0 then 1
  else C (1 / ((k j + ∑ i ∈ Finset.Ioc j n, k i : ℕ) : ℚ)) *
    (C (k j : ℚ) * X + C ((∑ i ∈ Finset.Ioc j n, k i : ℕ) : ℚ))

def statement : Prop :=
  ∀ (n : ℕ) (k : ℕ → ℕ), 1 ≤ n → ∑ i ∈ Finset.Icc 1 n, k i = n →
    X * ∑ l ∈ arrangements n k, X ^ changes l =
      C ((arrangements n k).card : ℚ) * ∏ j ∈ Finset.Icc 1 n, factor n k j

end TAOCP.S1_2_10.Ex18
