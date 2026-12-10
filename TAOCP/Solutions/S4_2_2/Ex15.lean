/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_2_2.Ex15

namespace TAOCP.S4_2_2.Ex15

open TAOCP.S4_2_1

/-- In binary, halving a floating point number is exact. -/
theorem fdiv_two {p : ℕ} {x : ℝ} (hx : IsFP 2 p x) : fdiv 2 p x 2 = x / 2 := by
  have e : x / 2 = x * ((2 : ℕ) : ℝ) ^ (-1 : ℤ) := by
    rw [Nat.cast_ofNat, zpow_neg_one]
    ring
  unfold fdiv
  rw [e]
  exact roundTo_of_isFP (by norm_num) (hx.mul_zpow (by norm_num) (-1))

/-- In binary, doubling a floating point number is exact. -/
theorem fadd_self {p : ℕ} {x : ℝ} (hx : IsFP 2 p x) : fadd 2 p x x = 2 * x := by
  have e : x + x = x * ((2 : ℕ) : ℝ) ^ (1 : ℤ) := by
    rw [Nat.cast_ofNat, zpow_one]
    ring
  unfold fadd
  rw [e, roundTo_of_isFP (by norm_num) (hx.mul_zpow (by norm_num) 1), Nat.cast_ofNat, zpow_one,
    mul_comm]

/-- With `u = v = 0.99999999`: `u ⊕ v = 2`, so `(u ⊕ v) ⊘ 2 = 1 > v`. -/
theorem decimal_example :
    fdiv 10 8 (fadd 10 8 (99999999 / 10 ^ 8 : ℚ) (99999999 / 10 ^ 8)) 2 = 1 := by
  decide +kernel

theorem solved : statement := by
  refine ⟨fun p hp u v hu hv huv => ?_, fun h => ?_⟩
  · have hw : IsFP 2 p (fadd 2 p u v) := roundTo_isFP (by norm_num) hp (u + v)
    rw [fdiv_two hw]
    have h1 : fadd 2 p u u ≤ fadd 2 p u v := by
      rw [fadd_comm u v]
      exact fadd_mono (by norm_num) hp u huv
    have h2 : fadd 2 p u v ≤ fadd 2 p v v := fadd_mono (by norm_num) hp v huv
    rw [fadd_self hu] at h1
    rw [fadd_self hv] at h2
    constructor <;> linarith
  · have hu : IsFP 10 8 (99999999 / 10 ^ 8 : ℚ) := ⟨99999999, -8, by norm_num, by norm_num⟩
    have := (h _ _ hu hu le_rfl).2
    rw [decimal_example] at this
    norm_num at this

end TAOCP.S4_2_2.Ex15
