/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_1.Ex17

/-! # Exercise 4.1-17: a solution

Write `β = 1 + i`. A number `z = d + β w` with digit `d` determines `d` by the parity of
`re z + im z`, and then `w`. For `z = i` this forces `d = 1` and `w = i` again, so `i` has no
finite representation. For `z = -1 + i` it forces `d = 0` and `w = i`, and for `z = -1` it forces
`d = 1` and `w = -1 + i`.
-/

namespace TAOCP.S4_1.Ex17

/-- `i` has no representation in radix `1 + i` with digits `0` and `1`. -/
theorem ne_i : ∀ L : List ℕ, (∀ d ∈ L, d ≤ 1) →
    Nat.ofDigits (⟨1, 1⟩ : GaussianInt) L ≠ ⟨0, 1⟩
  | [], _ => by simp [Zsqrtd.ext_iff, Nat.ofDigits]
  | d :: L, h => by
    have hd : d ≤ 1 := h d (by simp)
    have ih := ne_i L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    intro he
    simp only [Nat.ofDigits] at he
    generalize Nat.ofDigits (⟨1, 1⟩ : GaussianInt) L = v at he ih
    obtain ⟨x, y⟩ := v
    rw [Zsqrtd.ext_iff] at he
    interval_cases d
    · simp at he
      omega
    · simp at he
      apply ih
      rw [Zsqrtd.ext_iff]
      simp
      omega

/-- `-1 + i` has no representation in radix `1 + i` with digits `0` and `1`. -/
theorem ne_neg_one_add_i (L : List ℕ) (h : ∀ d ∈ L, d ≤ 1) :
    Nat.ofDigits (⟨1, 1⟩ : GaussianInt) L ≠ ⟨-1, 1⟩ := by
  cases L with
  | nil => simp [Zsqrtd.ext_iff, Nat.ofDigits]
  | cons d L =>
    have hd : d ≤ 1 := h d (by simp)
    have hi := ne_i L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    intro he
    simp only [Nat.ofDigits] at he
    generalize Nat.ofDigits (⟨1, 1⟩ : GaussianInt) L = v at he hi
    obtain ⟨x, y⟩ := v
    rw [Zsqrtd.ext_iff] at he
    interval_cases d
    · simp at he
      apply hi
      rw [Zsqrtd.ext_iff]
      simp
      omega
    · simp at he
      omega

/-- `-1` has no representation in radix `1 + i` with digits `0` and `1`. -/
theorem ne_neg_one (L : List ℕ) (h : ∀ d ∈ L, d ≤ 1) :
    Nat.ofDigits (⟨1, 1⟩ : GaussianInt) L ≠ ⟨-1, 0⟩ := by
  cases L with
  | nil => simp [Zsqrtd.ext_iff, Nat.ofDigits]
  | cons d L =>
    have hd : d ≤ 1 := h d (by simp)
    have hi := ne_neg_one_add_i L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    intro he
    simp only [Nat.ofDigits] at he
    generalize Nat.ofDigits (⟨1, 1⟩ : GaussianInt) L = v at he hi
    obtain ⟨x, y⟩ := v
    rw [Zsqrtd.ext_iff] at he
    interval_cases d
    · simp at he
      omega
    · simp at he
      apply hi
      rw [Zsqrtd.ext_iff]
      simp
      omega

/-- The solution of exercise 4.1-17: `-1` is not a radix `1 + i` number with digits `0`
and `1`. -/
theorem solved : statement := by
  unfold statement answer
  simp only [Bool.false_eq_true, iff_false]
  intro h
  obtain ⟨L, hL, he⟩ := h ⟨-1, 0⟩
  exact ne_neg_one L hL he

end TAOCP.S4_1.Ex17
