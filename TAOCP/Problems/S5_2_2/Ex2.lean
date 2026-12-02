/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 5.2.2-2 [M23]

The least number of exchanges of two entries that sort a permutation is the number of places minus the number of cycles. Equivalently, it is the sum over the cycles of the length minus one.

Kind: K3.
-/

namespace TAOCP.S5_2_2.Ex2

/-- The least `k` such that `σ` is a product of `k` transpositions equals the sum of `length - 1` over the cycles of `σ`. -/
def statement : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    sInf {k : ℕ | ∃ l : List (Equiv.Perm (Fin n)), l.length = k ∧ (∀ t ∈ l, t.IsSwap) ∧ l.prod = σ} =
      (σ.cycleType.map (fun m => m - 1)).sum

end TAOCP.S5_2_2.Ex2
