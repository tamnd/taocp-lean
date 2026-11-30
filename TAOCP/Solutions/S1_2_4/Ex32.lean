/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_4.Ex32

/-! # Exercise 1.2.4-32: a solution -/

namespace TAOCP.S1_2_4.Ex32

/-- The solution of exercise 1.2.4-32. -/
theorem solved : statement := by
  intro f n hn
  rw [Finset.sum_sigma', Finset.sum_sigma']
  have hc0 : ∀ c, c ∣ n → 0 < c := fun c h => Nat.pos_of_dvd_of_pos h hn
  refine Finset.sum_bij' (fun x _ => (⟨x.2, x.1 / x.2⟩ : (_ : ℕ) × ℕ)) (fun y _ => (⟨y.1 * y.2, y.1⟩ : (_ : ℕ) × ℕ))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, c⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hdn, _⟩, hcd, _⟩ := h
    refine ⟨⟨hcd.trans hdn, hn.ne'⟩, ?_, ?_⟩
    · exact Nat.div_dvd_div hcd hdn
    · exact (Nat.div_pos (Nat.le_of_dvd hn (hcd.trans hdn)) (hc0 c (hcd.trans hdn))).ne'
  · rintro ⟨c, e⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hcn, _⟩, hen, hn'⟩ := h
    have hc := hc0 c hcn
    have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hn' hen
    refine ⟨⟨?_, hn.ne'⟩, Dvd.intro _ rfl, mul_ne_zero hc.ne' he0⟩
    have := Nat.mul_dvd_mul_left c hen
    rwa [Nat.mul_div_cancel' hcn] at this
  · rintro ⟨d, c⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisors] at h
    obtain ⟨_, hcd, _⟩ := h
    simp only [Nat.mul_div_cancel' hcd]
  · rintro ⟨c, e⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisors] at h
    obtain ⟨⟨hcn, _⟩, _⟩ := h
    have hc := hc0 c hcn
    simp only [Nat.mul_div_cancel_left _ hc]
  · rintro ⟨d, c⟩ h
    simp only [Finset.mem_sigma, Nat.mem_divisors] at h
    obtain ⟨_, hcd, _⟩ := h
    simp only [Nat.mul_div_cancel' hcd]

end TAOCP.S1_2_4.Ex32
