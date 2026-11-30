/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Combinatorics.Enumerative.Stirling

/-!
# Stirling numbers

The book writes `[n k]` (brackets) for the Stirling numbers of the first kind and `{n k}` (braces) for the Stirling numbers of the second kind (Section 1.2.6). The first kind in the book is unsigned. Mathlib has both as `Nat.stirlingFirst` (unsigned) and `Nat.stirlingSecond`, so the names here are thin aliases with the book's recurrences as lemmas.
-/

namespace TAOCP

/-- Knuth's Stirling number of the first kind `[n k]`, unsigned (Section 1.2.6). It counts the permutations of `n` objects with `k` cycles. -/
def stirling1 (n k : ℕ) : ℕ := Nat.stirlingFirst n k

/-- Knuth's Stirling number of the second kind `{n k}` (Section 1.2.6). It counts the partitions of a set of `n` objects into `k` nonempty blocks. -/
def stirling2 (n k : ℕ) : ℕ := Nat.stirlingSecond n k

theorem stirling1_eq (n k : ℕ) : stirling1 n k = Nat.stirlingFirst n k := rfl

theorem stirling2_eq (n k : ℕ) : stirling2 n k = Nat.stirlingSecond n k := rfl

/-- The recurrence of the first kind: `[n+1, k+1] = n [n, k+1] + [n, k]`. -/
theorem stirling1_succ_succ (n k : ℕ) :
    stirling1 (n + 1) (k + 1) = n * stirling1 n (k + 1) + stirling1 n k := by
  simp [stirling1, Nat.stirlingFirst]

/-- The recurrence of the second kind: `{n+1, k+1} = (k+1) {n, k+1} + {n, k}`. -/
theorem stirling2_succ_succ (n k : ℕ) :
    stirling2 (n + 1) (k + 1) = (k + 1) * stirling2 n (k + 1) + stirling2 n k := by
  simp [stirling2, Nat.stirlingSecond]

end TAOCP
