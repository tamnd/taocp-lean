/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 5.3.4-12 [M20]

Call a finite sequence bitonic when it falls (weakly) down to some position and then rises (weakly) after it. Take two such sequences of one length and form the entry-wise larger and entry-wise smaller sequence. Must both results be bitonic again? The answer is no: the larger one always is, the smaller one need not be. The statement below is the negation of the claim that both always are.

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
