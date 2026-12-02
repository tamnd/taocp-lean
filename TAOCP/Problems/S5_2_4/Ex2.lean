/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_4

/-!
# Exercise 5.2.4-2 [M24]

Merge `m` records of one file with `n` records of another, `m, n ≥ 1`, when each of the `(m + n).choose m` ways to interleave them is equally likely. The number of comparisons of the merge loop (the number of times step M2 runs) is `TAOCP.S5_2_4.cmps`. An interleaving is the set `S` of the `m` places of the first file among the places `0, ..., m + n - 1`, and the keys of the two files are the places themselves, in increasing order. The statement says that the mean of the count is `m + n - m / (n + 1) - n / (m + 1)`, that its variance is `E S² - (E S)²` for `E S = m / (n + 1) + n / (m + 1)` and `E S² = 2 (m (m + n + 1) / ((n + 1) (n + 2)) + n (m + n + 1) / ((m + 1) (m + 2))) - E S`, so that the standard deviation is the square root of this variance, that the smallest count is `min m n`, and that the largest is `m + n - 1`. The subtraction `m + n - 1` in `ℕ` cannot truncate, since `m, n ≥ 1`.

Kind: K3.
-/

open Finset

namespace TAOCP.S5_2_4.Ex2

/-- The number of comparisons for the interleaving `S`. -/
def count (m n : ℕ) (S : Finset ℕ) : ℕ :=
  TAOCP.S5_2_4.cmps (fun b : ℕ => b) (S.sort (· ≤ ·)) ((range (m + n) \ S).sort (· ≤ ·))

def statement : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    let ES : ℝ := (m : ℝ) / (n + 1) + (n : ℝ) / (m + 1)
    let ES2 : ℝ := 2 * ((m : ℝ) * (m + n + 1) / ((n + 1) * (n + 2)) +
      (n : ℝ) * (m + n + 1) / ((m + 1) * (m + 2))) - ES
    let mean : ℝ := (∑ S ∈ powersetCard m (range (m + n)), (count m n S : ℝ)) /
      ((m + n).choose m)
    mean = m + n - ES ∧
    (∑ S ∈ powersetCard m (range (m + n)), ((count m n S : ℝ) - mean) ^ 2) /
      ((m + n).choose m) = ES2 - ES ^ 2 ∧
    (∀ S ∈ powersetCard m (range (m + n)), min m n ≤ count m n S ∧ count m n S ≤ m + n - 1) ∧
    (∃ S ∈ powersetCard m (range (m + n)), count m n S = min m n) ∧
    (∃ S ∈ powersetCard m (range (m + n)), count m n S = m + n - 1)

end TAOCP.S5_2_4.Ex2
