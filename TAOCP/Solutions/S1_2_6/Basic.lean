/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6

/-!
# Helpers for the solutions of Section 1.2.6

Small lemmas shared by the solution files: turning a sum over all integers with finite support into a sum over `range`, and the shift of a sum over the integers.
-/

namespace TAOCP.S1_2_6

/-- A sum over all integers whose terms vanish outside `0 ≤ k ≤ N` is a sum over `range (N + 1)`. -/
theorem finsum_int_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℤ → M) (N : ℕ)
    (h0 : ∀ k : ℤ, k < 0 → f k = 0) (h1 : ∀ k : ℤ, (N : ℤ) < k → f k = 0) :
    ∑ᶠ k : ℤ, f k = ∑ k ∈ Finset.range (N + 1), f (k : ℤ) := by
  rw [finsum_eq_sum_of_support_subset f (s := (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ))]
  · rw [Finset.sum_image]
    intro a _ b _ h
    exact_mod_cast h
  · intro k hk
    rw [Function.mem_support] at hk
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    by_cases hk0 : k < 0
    · exact absurd (h0 k hk0) hk
    · by_cases hkN : (N : ℤ) < k
      · exact absurd (h1 k hkN) hk
      · exact ⟨k.toNat, by omega, by omega⟩

end TAOCP.S1_2_6
