/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Notation

/-!
# Eulerian numbers

The book writes `<n k>` (angle brackets) for the Eulerian numbers, the number of permutations of `n` objects with `k` ascents (Section 5.1.3). This file defines `TAOCP.eulerian` by the recurrence of Section 5.1.3: `<n, k> = (k+1) <n-1, k> + (n-k) <n-1, k-1>`.
-/

namespace TAOCP

/-- Knuth's Eulerian number `<n k>` of Section 5.1.3. In the last case the factor `n - k` is truncated subtraction on `ℕ`. It is exact when `k ≤ n`, and when `k > n` the other factor `eulerian n k` is zero, so the truncation does not change the value. -/
def eulerian : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k

@[simp]
theorem eulerian_zero_zero : eulerian 0 0 = 1 := rfl

@[simp]
theorem eulerian_succ_zero (n : ℕ) : eulerian (n + 1) 0 = 1 := rfl

end TAOCP
