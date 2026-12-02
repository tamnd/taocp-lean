/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 5.3.4-12 [M20]

A sequence `z` of length `n` is bitonic if it is nonincreasing up to some position `k` and nondecreasing from `k` on. Prove or disprove: if `x` and `y` are bitonic sequences of the same length, so are their componentwise maximum and componentwise minimum. The answer is that the claim fails (the maximum is always bitonic, the minimum need not be), so the statement below is the negation of the claim.

Kind: K1.
-/

namespace TAOCP.S5_3_4.Ex12

/-- `z 0, ..., z (n - 1)` is nonincreasing up to position `k` and nondecreasing from `k` on. -/
def Bitonic (n : ℕ) (z : ℕ → ℕ) : Prop :=
  ∃ k, k < n ∧ (∀ i j, i ≤ j → j ≤ k → z j ≤ z i) ∧ (∀ i j, k ≤ i → i ≤ j → j < n → z i ≤ z j)

def statement : Prop :=
  ¬ ∀ (n : ℕ) (x y : ℕ → ℕ), Bitonic n x → Bitonic n y →
    Bitonic n (fun i => max (x i) (y i)) ∧ Bitonic n (fun i => min (x i) (y i))

end TAOCP.S5_3_4.Ex12
