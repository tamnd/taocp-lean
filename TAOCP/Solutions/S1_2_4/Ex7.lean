/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex7

/-! # Exercise 1.2.4-7: a solution -/

namespace TAOCP.S1_2_4.Ex7

/-- The floor part, in terms of fractional parts. -/
theorem floor_part (x y : ℝ) :
    ⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋ ∧ (⌊x⌋ + ⌊y⌋ = ⌊x + y⌋ ↔ Int.fract x + Int.fract y < 1) := by
  have hx : x + y = ((⌊x⌋ + ⌊y⌋ : ℤ) : ℝ) + (Int.fract x + Int.fract y) := by
    push_cast; unfold Int.fract; ring
  have h0 : 0 ≤ Int.fract x + Int.fract y := add_nonneg (Int.fract_nonneg x) (Int.fract_nonneg y)
  have hf : ⌊x + y⌋ = ⌊x⌋ + ⌊y⌋ + ⌊Int.fract x + Int.fract y⌋ := by
    rw [hx, Int.floor_intCast_add]
  have hz : 0 ≤ ⌊Int.fract x + Int.fract y⌋ := Int.floor_nonneg.2 h0
  refine ⟨by omega, ?_⟩
  rw [hf]
  constructor
  · intro h
    have : ⌊Int.fract x + Int.fract y⌋ = 0 := by omega
    exact (Int.floor_eq_zero_iff.1 this).2
  · intro h
    have : ⌊Int.fract x + Int.fract y⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨h0, h⟩
    omega

/-- The solution of exercise 1.2.4-7. -/
theorem solved : statement := by
  intro x y
  have hk : ∀ t : ℝ, kmod t 1 = Int.fract t := fun t => by
    unfold kmod
    rw [div_one, one_mul]
    rfl
  simp only [hk]
  refine ⟨floor_part x y, ?_⟩
  obtain ⟨h1, h2⟩ := floor_part (-x) (-y)
  have c : ∀ t : ℝ, ⌈t⌉ = -⌊-t⌋ := fun t => by rw [Int.floor_neg, neg_neg]
  rw [c (x + y), c x, c y, neg_add]
  refine ⟨by omega, ?_⟩
  constructor
  · intro h; exact h2.1 (by omega)
  · intro h; have := h2.2 h; omega

end TAOCP.S1_2_4.Ex7
