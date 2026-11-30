/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex34

/-! # Exercise 1.2.4-34: a solution -/

namespace TAOCP.S1_2_4.Ex34

/-- The solution of exercise 1.2.4-34. -/
theorem solved : statement := by
  intro b hb
  have hb0 : 0 < b := by linarith
  constructor
  · intro h
    have h1 := h b hb.le
    rw [Real.logb_self_eq_one hb] at h1
    simp only [Int.floor_one] at h1
    by_contra hnot
    -- b is not a natural number
    have hfl : ((⌊b⌋₊ : ℕ) : ℝ) < b := by
      rcases (Nat.floor_le hb0.le).lt_or_eq with h' | h'
      · exact h'
      · exact absurd ⟨⌊b⌋₊, h'.symm⟩ hnot
    have hge : 1 ≤ ⌊b⌋₊ := Nat.le_floor (by simpa using hb.le)
    have hcast : ⌊b⌋ = (⌊b⌋₊ : ℤ) := by
      rw [← Int.natCast_floor_eq_floor hb0.le]
    have hlt : Real.logb b ⌊b⌋ < 1 := by
      rw [Real.logb_lt_iff_lt_rpow hb (by rw [hcast]; exact_mod_cast hge)]
      rw [Real.rpow_one, hcast]; exact_mod_cast hfl
    have hnn : 0 ≤ Real.logb b ⌊b⌋ := by
      apply Real.logb_nonneg hb
      rw [hcast]; exact_mod_cast hge
    have : ⌊Real.logb b ⌊b⌋⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hnn, hlt⟩
    omega
  · rintro ⟨k, rfl⟩ x hx
    have hx0 : 0 < x := by linarith
    have hfx : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.2 (by simpa using hx)
    have hfx0 : (0 : ℝ) < ⌊x⌋ := by exact_mod_cast hfx
    have hnn1 : 0 ≤ Real.logb (k : ℝ) x := Real.logb_nonneg hb hx
    have hnn2 : 0 ≤ Real.logb (k : ℝ) ⌊x⌋ := Real.logb_nonneg hb (by exact_mod_cast hfx)
    have key : ∀ m : ℤ, (m : ℝ) ≤ Real.logb (k : ℝ) x ↔ (m : ℝ) ≤ Real.logb (k : ℝ) ⌊x⌋ := by
      intro m
      by_cases hm : m < 0
      · have : (m : ℝ) < 0 := by exact_mod_cast hm
        constructor <;> intro _ <;> linarith
      · push Not at hm
        lift m to ℕ using hm
        have e : ∀ y : ℝ, 0 < y → (((m : ℤ) : ℝ) ≤ Real.logb (k : ℝ) y ↔ ((k ^ m : ℤ) : ℝ) ≤ y) := by
          intro y hy
          rw [Int.cast_natCast, Real.le_logb_iff_rpow_le hb hy, Real.rpow_natCast]
          push_cast; rfl
        rw [e x hx0, e _ hfx0]
        constructor
        · intro h; exact_mod_cast Int.le_floor.2 h
        · intro h; exact le_trans h (Int.floor_le x)
    apply le_antisymm
    · exact Int.le_floor.2 ((key _).1 (Int.floor_le _))
    · exact Int.le_floor.2 ((key _).2 (Int.floor_le _))

end TAOCP.S1_2_4.Ex34
