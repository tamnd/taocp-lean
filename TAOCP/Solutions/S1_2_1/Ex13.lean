/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_1
import TAOCP.Problems.S1_2_1.Ex13

/-! # Exercise 1.2.1-13: a solution -/

namespace TAOCP.S1_2_1.Ex13

/-- The invariant of the computation, by label. The clock is `t`. -/
def Inv (n : ℕ) : (Label × Store) × ℕ → Prop
  | ((.E1, s), t) => t = 0 ∧ s.n = n ∧ 0 < n
  | ((.E2, s), t) => s.n = n ∧ 0 < s.d ∧ s.d ≤ n ∧ t + 3 * s.d ≤ 3 * n + 1
  | ((.E3, s), t) => s.n = n ∧ 0 < s.d ∧ s.d ≤ n ∧ t + 3 * s.d ≤ 3 * n + 2 ∧ s.r = s.c % s.d
  | ((.E4, s), t) =>
      s.n = n ∧ 0 < s.d ∧ s.d ≤ n ∧ t + 3 * s.d ≤ 3 * n + 3 ∧ s.r = s.c % s.d ∧ 0 < s.r
  | ((.done, s), t) => s.n = n ∧ 0 < s.d ∧ t + 3 * s.d ≤ 3 * n + 3

theorem Inv_bound {n : ℕ} : ∀ {x : (Label × Store) × ℕ}, Inv n x → x.2 ≤ 3 * n := by
  rintro ⟨⟨l, s⟩, t⟩ h
  cases l <;> simp only [Inv] at h <;> simp only <;> omega

theorem Inv_step {n : ℕ} : ∀ x : (Label × Store) × ℕ, Inv n x → Inv n (stepT x) := by
  rintro ⟨⟨l, s⟩, t⟩ h
  cases l with
  | E1 =>
    simp only [Inv] at h
    simp only [stepT, step, Inv]
    simp [h.2.1]
    omega
  | E2 =>
    simp only [Inv] at h
    simp only [stepT, step, Inv]
    simp
    omega
  | E3 =>
    simp only [Inv] at h
    by_cases hr : s.r = 0
    · simp only [stepT, step, Inv, hr]
      simp
      omega
    · simp only [stepT, step, Inv, hr]
      simp
      omega
  | E4 =>
    simp only [Inv] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hlt : s.c % s.d < s.d := Nat.mod_lt _ h2
    simp only [stepT, step, Inv, Store.e4]
    simp
    omega
  | done =>
    simp only [Inv] at h
    simp only [stepT, Inv]
    simp
    omega

/-- The solution of exercise 1.2.1-13. -/
theorem solved : statement := by
  intro m n _ hn k
  have : ∀ k, Inv n (stepT^[k] (start m n, 0)) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, hn⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact Inv_step _ ih
  exact Inv_bound (this k)

end TAOCP.S1_2_1.Ex13
