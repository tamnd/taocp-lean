/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_1.Ex12

/-! # Exercise 1.2.1-12: a solution -/

namespace TAOCP.S1_2_1.Ex12

/-- The invariant, by label. At E1 only the inputs are known. -/
def Inv : Label × Store → Prop
  | (.E1, s) => s.m = 1 ∧ s.n = Real.sqrt 2
  | (.E2, s) => s.m = 1 ∧ s.n = Real.sqrt 2 ∧ s.a' * s.m + s.b' * s.n = s.c ∧
      s.a * s.m + s.b * s.n = s.d ∧ s.a' * s.b - s.a * s.b' ≠ 0
  | (.E3, s) => s.m = 1 ∧ s.n = Real.sqrt 2 ∧ s.a' * s.m + s.b' * s.n = s.c ∧
      s.a * s.m + s.b * s.n = s.d ∧ s.a' * s.b - s.a * s.b' ≠ 0 ∧
      s.q = ⌊s.c / s.d⌋ ∧ s.r = kmod s.c s.d
  | (.E4, s) => s.m = 1 ∧ s.n = Real.sqrt 2 ∧ s.a' * s.m + s.b' * s.n = s.c ∧
      s.a * s.m + s.b * s.n = s.d ∧ s.a' * s.b - s.a * s.b' ≠ 0 ∧
      s.q = ⌊s.c / s.d⌋ ∧ s.r = kmod s.c s.d ∧ s.r ≠ 0
  | (.done, _) => False

/-- An integer combination `u + v √2` is zero only for `u = v = 0`. -/
theorem comb_eq_zero {u v : ℤ} (h : (u : ℝ) + v * Real.sqrt 2 = 0) : u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · subst hv
    simp at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    apply irrational_sqrt_two
    refine ⟨-(u : ℚ) / v, ?_⟩
    have : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    push_cast
    field_simp
    linarith

theorem Inv_step : ∀ x : Label × Store, Inv x → Inv (step x) := by
  rintro ⟨l, s⟩ h
  cases l with
  | E1 =>
    obtain ⟨h1, h2⟩ := h
    simp only [step, Inv]
    refine ⟨h1, h2, ?_, ?_, ?_⟩ <;> simp [h1, h2]
  | E2 =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    show Inv (Label.E3, _)
    exact ⟨h1, h2, h3, h4, h5, rfl, rfl⟩
  | E3 =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    by_cases hr : s.r = 0
    · exfalso
      have fm := floor_mul_add_kmod s.c s.d
      rw [← h6, ← h7] at fm
      have hc : s.c = s.d * s.q := by rw [hr] at fm; linarith
      rw [h1, h2] at h3 h4
      have e : (((s.a' - s.q * s.a : ℤ)) : ℝ) + ((s.b' - s.q * s.b : ℤ) : ℝ) * Real.sqrt 2 = 0 := by
        push_cast
        linear_combination h3 - (s.q : ℝ) * h4 + hc
      obtain ⟨e1, e2⟩ := comb_eq_zero e
      apply h5
      have e1' : s.a' = s.q * s.a := by linarith
      have e2' : s.b' = s.q * s.b := by linarith
      rw [e1', e2']; ring
    · simp only [step, hr, if_false, Inv]
      exact ⟨h1, h2, h3, h4, h5, h6, h7, hr⟩
  | E4 =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    simp only [step, Inv]
    refine ⟨h1, h2, h4, ?_, ?_⟩
    · have fm := floor_mul_add_kmod s.c s.d
      rw [← h6, ← h7] at fm
      push_cast
      linear_combination h3 - (s.q : ℝ) * h4 - fm
    · intro e; apply h5; linear_combination (-1 : ℤ) * e
  | done => exact h.elim

/-- The solution of exercise 1.2.1-12. -/
theorem solved : statement := by
  intro k
  have : ∀ k, Inv (step^[k] (start 1 (Real.sqrt 2))) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact Inv_step _ ih
  intro h
  have := this k
  rw [show (step^[k] (start 1 (Real.sqrt 2))) = ((step^[k] (start 1 (Real.sqrt 2))).1,
    (step^[k] (start 1 (Real.sqrt 2))).2) from rfl, h] at this
  exact this

end TAOCP.S1_2_1.Ex12
