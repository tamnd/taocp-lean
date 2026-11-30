/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Rat.Floor

/-!
# Floor, ceiling and Knuth's mod

The book uses `⌊x⌋` and `⌈x⌉` for the floor and the ceiling of a real number (Section 1.2.4). These are `Int.floor` and `Int.ceil` of Mathlib, with the same notation, so this file does not define them again.

The book defines `x mod y` for all real `x` and `y` (Section 1.2.4, Eq. (1)): `x mod y = x - y⌊x/y⌋` when `y ≠ 0`, and `x mod 0 = x`. This file defines it as `TAOCP.kmod`. The sign of `kmod x y` is the sign of `y`, so `kmod` is not `Int.emod` when `y < 0`. On integers it is `Int.fmod`, the mod of the floor division, for every divisor, and this file proves that bridge. The bridge to `Int.emod` is for a natural divisor only.
-/

namespace TAOCP

variable {K : Type*} [Field K] [LinearOrder K] [FloorRing K]

/-- Knuth's `x mod y` of Section 1.2.4, Eq. (1). Division by zero in Lean gives zero, so the formula gives `kmod x 0 = x` with no special case, as the book asks. -/
def kmod (x y : K) : K := x - y * ⌊x / y⌋

@[simp]
theorem kmod_zero (x : K) : kmod x 0 = x := by
  simp [kmod]

theorem kmod_def (x y : K) : kmod x y = x - y * ⌊x / y⌋ := rfl

/-- The book's equation `x = y⌊x/y⌋ + x mod y`. -/
theorem floor_mul_add_kmod (x y : K) : y * ⌊x / y⌋ + kmod x y = x := by
  simp [kmod]

/-- For an integer `a` and a natural number `d`, Knuth's mod is `Int.emod`. -/
theorem kmod_intCast_natCast [IsStrictOrderedRing K] (a : ℤ) (d : ℕ) :
    kmod (a : K) (d : K) = ((a % (d : ℤ) : ℤ) : K) := by
  have h : ⌊(a : K) / (d : K)⌋ = a / (d : ℤ) := by
    rw [← Rat.floor_intCast_div_natCast, ← Rat.floor_cast (α := K)]
    push_cast
    rfl
  rw [kmod, h, Int.emod_def]
  push_cast
  ring

/-- For integers `a` and `b`, Knuth's mod is `Int.fmod`, with no condition on the sign of `b`. -/
theorem kmod_intCast [IsStrictOrderedRing K] (a b : ℤ) :
    kmod (a : K) (b : K) = ((Int.fmod a b : ℤ) : K) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  have e : (a : K) = b * (a.fdiv b : K) + (a.fmod b : K) := by
    exact_mod_cast (Int.mul_fdiv_add_fmod a b).symm
  have hfl : ⌊(a : K) / b⌋ = Int.fdiv a b := by
    rw [Int.floor_eq_iff]
    rcases hb0.lt_or_gt with hb | hb
    · have hbK : (b : K) < 0 := by exact_mod_cast hb
      have h1 := Int.fmod_nonneg_of_pos (-a) (Int.neg_pos.mpr hb)
      have h2 := Int.fmod_lt_of_pos (-a) (Int.neg_pos.mpr hb)
      rw [Int.neg_fmod_neg] at h1 h2
      have r1 : ((a.fmod b : ℤ) : K) ≤ 0 := by exact_mod_cast (by omega : a.fmod b ≤ 0)
      have r2 : (b : K) < ((a.fmod b : ℤ) : K) := by exact_mod_cast (by omega : b < a.fmod b)
      rw [le_div_iff_of_neg hbK, div_lt_iff_of_neg hbK]
      constructor <;> linarith
    · have hbK : (0 : K) < b := by exact_mod_cast hb
      have r1 : (0 : K) ≤ ((a.fmod b : ℤ) : K) := by exact_mod_cast Int.fmod_nonneg_of_pos a hb
      have r2 : ((a.fmod b : ℤ) : K) < b := by exact_mod_cast Int.fmod_lt_of_pos a hb
      rw [le_div_iff₀ hbK, div_lt_iff₀ hbK]
      constructor <;> linarith
  rw [kmod, hfl, Int.fmod_def]
  push_cast
  ring

end TAOCP
