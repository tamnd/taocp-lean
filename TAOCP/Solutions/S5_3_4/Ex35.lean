/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_3_4.Ex35

namespace TAOCP.S5_3_4.Ex35

open TAOCP.S5_3_4

/-- The input that swaps lines `i` and `i + 1` is left alone by every standard comparator other
than `(i, i + 1)`. -/
theorem eval_swap_input (i : ℕ) (net : Network)
    (h : ∀ c ∈ net, c.1 < c.2 ∧ c ≠ (i, i + 1)) :
    eval net (fun k => Equiv.swap i (i + 1) k) = fun k => Equiv.swap i (i + 1) k := by
  induction net with
  | nil => rfl
  | cons c net ih =>
    have hc := h c (by simp)
    rw [eval_cons, Comp.apply_of_le]
    · exact ih (fun d hd => h d (by simp [hd]))
    · obtain ⟨h1, h2⟩ := hc
      have h3 : ¬ (c.1 = i ∧ c.2 = i + 1) := fun hh => h2 (Prod.ext hh.1 hh.2)
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega

theorem solved : statement := by
  intro n net hstd hs i hi
  by_contra hmem
  have h : ∀ c ∈ net, c.1 < c.2 ∧ c ≠ (i, i + 1) :=
    fun c hc => ⟨hstd c hc, fun he => hmem (he ▸ hc)⟩
  have e := eval_swap_input i net h
  have := hs (fun k => Equiv.swap i (i + 1) k) i (i + 1) (by omega) hi
  rw [e] at this
  simp only [Nat.zero_add, Equiv.swap_apply_left, Equiv.swap_apply_right] at this
  omega

end TAOCP.S5_3_4.Ex35
