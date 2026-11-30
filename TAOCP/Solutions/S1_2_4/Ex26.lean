/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex26

/-! # Exercise 1.2.4-26: a solution -/

namespace TAOCP.S1_2_4.Ex26

/-- The solution of exercise 1.2.4-26. -/
theorem solved : statement := by
  intro p hp h2 a
  intro b
  haveI := Fact.mk hp
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h h2
    · exact h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  by_cases hd : (p : ℤ) ∣ a
  · left
    have : (p : ℤ) ∣ b := dvd_pow hd (by omega)
    exact Int.emod_eq_zero_of_dvd this
  · right
    have hne : (a : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hsq : (b : ZMod p) * b = 1 := by
      have : (b : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2) := by simp [b]
      rw [this, ← pow_add, ← two_mul]
      have : 2 * ((p - 1) / 2) = p - 1 := by omega
      rw [this]
      exact ZMod.pow_card_sub_one_eq_one hne
    rcases mul_self_eq_one_iff.1 hsq with h | h
    · left
      have h3 : b ≡ 1 [ZMOD p] := (ZMod.intCast_eq_intCast_iff _ _ p).1 (by simpa using h)
      have h1 : (1 : ℤ) % p = 1 := Int.emod_eq_of_lt (by norm_num) hp1
      unfold Int.ModEq at h3
      rw [h3, h1]
    · right
      have h3 : b ≡ -1 [ZMOD p] := (ZMod.intCast_eq_intCast_iff _ _ p).1 (by simpa using h)
      have h4 : (-1 : ℤ) ≡ (p : ℤ) - 1 [ZMOD p] := by
        apply Int.modEq_iff_dvd.2
        exact ⟨1, by ring⟩
      have h5 : ((p : ℤ) - 1) % p = (p : ℤ) - 1 := Int.emod_eq_of_lt (by omega) (by omega)
      have := h3.trans h4
      unfold Int.ModEq at this
      rw [this, h5]

end TAOCP.S1_2_4.Ex26
