/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_1.Ex13

/-! # Exercise 4.1-13: a solution -/

namespace TAOCP.S4_1.Ex13

/-- The solution of exercise 4.1-13: `(1.909090...)₋₁₀` and `(0.090909...)₋₁₀` are both
`1 / 11`. -/
theorem solved : statement := by
  unfold statement answer
  simp only [iff_true]
  set r : ℝ := (-10 : ℝ)⁻¹ with hr
  have hr2 : r ^ 2 = 1 / 100 := by rw [hr]; norm_num
  have hgeo : HasSum (fun m : ℕ => (1 / 100 : ℝ) ^ m) (100 / 99) := by
    convert hasSum_geometric_of_lt_one (r := (1 / 100 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  refine ⟨1 / 11, fun k => if k = 0 then 1 else if k % 2 = 1 then 9 else 0,
    fun k => if k ≠ 0 ∧ k % 2 = 0 then 9 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs <;> norm_num
  · intro k
    dsimp only
    split_ifs <;> norm_num
  · intro h
    have := congrFun h 0
    simp at this
  · have hodd : HasSum (fun k : ℕ => if k % 2 = 1 then (9 : ℝ) * r ^ k else 0) (-10 / 11) := by
      have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := fun a b h => by
        simp only at h
        omega
      rw [← hinj.hasSum_iff]
      · convert hgeo.mul_left (9 * r) using 1
        · funext m
          simp only [Function.comp_apply]
          rw [if_pos (by omega), pow_succ, pow_mul, hr2]
          ring
        · rw [hr]
          norm_num
      · intro k hk
        rw [if_neg]
        intro h1
        exact hk ⟨k / 2, by show 2 * (k / 2) + 1 = k; omega⟩
    have h0 : HasSum (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    convert h0.add hodd using 1
    · funext k
      dsimp only
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [if_neg hk.ne', if_neg hk.ne']
        split_ifs <;> simp
    · norm_num
  · have heven : HasSum (fun k : ℕ => if k ≠ 0 ∧ k % 2 = 0 then (9 : ℝ) * r ^ k else 0)
        (1 / 11) := by
      have hinj : Function.Injective (fun m : ℕ => 2 * m + 2) := fun a b h => by
        simp only at h
        omega
      rw [← hinj.hasSum_iff]
      · convert hgeo.mul_left (9 / 100) using 1
        · funext m
          simp only [Function.comp_apply]
          rw [if_pos (by omega), show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul, hr2, pow_succ]
          ring
        · norm_num
      · intro k hk
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hk ⟨k / 2 - 1, by show 2 * (k / 2 - 1) + 2 = k; omega⟩
    convert heven using 1
    funext k
    dsimp only
    split_ifs <;> simp

end TAOCP.S4_1.Ex13
