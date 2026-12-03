/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_1.Ex19

/-! # Exercise 4.1-19: a solution

For `m` outside the range, take the digit `a ∈ D` with `a ≡ m` and write `m = a + b m'`. If
`(b - 1) m > -min D` then `m' < m` and `(b - 1) m' > -max D`; if `(b - 1) m < -max D` then
`m' > m` and `(b - 1) m' < -min D`. So the distance of `(b - 1) m` from the range decreases, and
the process ends inside the range.
-/

namespace TAOCP.S4_1.Ex19

/-- The solution of exercise 4.1-19. -/
theorem solved : statement := by
  intro b D hne hb hD
  constructor
  · intro h m _ _
    exact h m
  have hmax : ∀ a ∈ D, a ≤ D.max' hne := fun a ha => Finset.le_max' D a ha
  have hmin : ∀ a ∈ D, D.min' hne ≤ a := fun a ha => Finset.min'_le D a ha
  have hNM : D.min' hne ≤ D.max' hne := (hmin _ hne.choose_spec).trans (hmax _ hne.choose_spec)
  generalize D.max' hne = M at hmax hNM
  generalize D.min' hne = N at hmin hNM
  intro hr m
  induction hμ : ((b - 1) * m + N).toNat + (-M - (b - 1) * m).toNat using
    Nat.strong_induction_on generalizing m with
  | _ n ih =>
  by_cases hin : -M ≤ (b - 1) * m ∧ (b - 1) * m ≤ -N
  · exact hr m hin.1 hin.2
  obtain ⟨a, ⟨haD, ham⟩, -⟩ := hD m
  obtain ⟨m', hm'⟩ := ham.dvd
  have haN := hmin a haD
  have haM := hmax a haD
  have k1 : b * ((b - 1) * m') = (b - 1) * m - (b - 1) * a := by linear_combination (1 - b) * hm'
  have hlt : ((b - 1) * m' + N).toNat + (-M - (b - 1) * m').toNat < n := by
    rw [← hμ]
    rcases not_and_or.mp hin with h1 | h1
    · push_neg at h1
      have e1 : m < m' := by nlinarith
      have e2 : (b - 1) * m < (b - 1) * m' := mul_lt_mul_of_pos_left e1 (by linarith)
      have k2 : (b - 1) * N ≤ (b - 1) * a := mul_le_mul_of_nonneg_left haN (by linarith)
      have k3 : b * ((b - 1) * m' + N) < 0 := by linarith
      have e3 : (b - 1) * m' + N < 0 := by nlinarith
      generalize (b - 1) * m = P at *
      generalize (b - 1) * m' = P' at *
      omega
    · push_neg at h1
      have e1 : m' < m := by nlinarith
      have e2 : (b - 1) * m' < (b - 1) * m := mul_lt_mul_of_pos_left e1 (by linarith)
      have k2 : (b - 1) * a ≤ (b - 1) * M := mul_le_mul_of_nonneg_left haM (by linarith)
      have k3 : 0 < b * ((b - 1) * m' + M) := by linarith
      have e3 : 0 < (b - 1) * m' + M := by nlinarith
      generalize (b - 1) * m = P at *
      generalize (b - 1) * m' = P' at *
      omega
  obtain ⟨L, hL0, hLD, hLv⟩ := ih _ hlt m' rfl
  refine ⟨a :: L, List.cons_ne_nil _ _, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [haD, hLD x hx]
  · simp only [eval_cons, id, hLv]
    linarith

end TAOCP.S4_1.Ex19
