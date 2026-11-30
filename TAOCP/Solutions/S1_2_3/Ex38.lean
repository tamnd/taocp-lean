/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TAOCP.Problems.S1_2_3.Ex38

/-! # Exercise 1.2.3-38: a solution

The proof is by induction on the size.
Subtract the first row from the other rows, then subtract a multiple of the first column from the other columns.
The first row becomes zero except for its first entry.
The lower right block is then the Cauchy matrix of the remaining variables, with a factor on each row and on each column.
-/

namespace TAOCP.S1_2_3.Ex38

open Matrix Finset

variable {K : Type*} [Field K]

/-- One step of the induction: the determinant of size `n + 1` in terms of the determinant of size `n` for the variables of index at least one. -/
theorem det_step {n : ℕ} (x y : Fin (n + 1) → K) (h : ∀ i j, x i + y j ≠ 0) :
    (Matrix.of fun i j : Fin (n + 1) => 1 / (x i + y j)).det =
      1 / (x 0 + y 0) * ((∏ i : Fin n, (x 0 - x i.succ) / (x i.succ + y 0)) *
        ((∏ j : Fin n, (y 0 - y j.succ) / (x 0 + y j.succ)) *
        (Matrix.of fun i j : Fin n => 1 / (x i.succ + y j.succ)).det)) := by
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j =>
    Fin.cases (1 / (x 0 + y j))
      (fun i => (x 0 - x i.succ) / ((x i.succ + y j) * (x 0 + y j))) i with hB
  set B' : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 / (x 0 + y 0)) (fun _ => 0) j)
      (fun i => Fin.cases ((x 0 - x i.succ) / ((x i.succ + y 0) * (x 0 + y 0)))
        (fun j => (x 0 - x i.succ) / (x i.succ + y 0) *
          ((y 0 - y j.succ) / (x 0 + y j.succ) * (1 / (x i.succ + y j.succ)))) j) i with hB'
  have h1 : (Matrix.of fun i j : Fin (n + 1) => 1 / (x i + y j)).det = B.det := by
    refine det_eq_of_forall_row_eq_smul_add_const (fun i => Fin.cases 0 (fun _ => 1) i) 0 rfl ?_
    intro i j
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · simp [hB]
    · have h1 := h i.succ j
      have h2 := h 0 j
      simp only [hB, of_apply, Fin.cases_zero, Fin.cases_succ]
      field_simp
      ring
  have h2 : B.det = B'.det := by
    rw [← det_transpose B, ← det_transpose B']
    refine det_eq_of_forall_row_eq_smul_add_const
      (fun j => Fin.cases 0 (fun j => (x 0 + y 0) / (x 0 + y j.succ)) j) 0 rfl ?_
    intro j i
    simp only [transpose_apply]
    have h00 := h 0 0
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · simp [hB, hB']
    · have := h 0 j.succ
      simp only [hB, hB', of_apply, Fin.cases_zero, Fin.cases_succ]
      field_simp
      ring
    · simp [hB, hB']
    · have := h 0 j.succ
      have := h i.succ 0
      have := h i.succ j.succ
      simp only [hB, hB', of_apply, Fin.cases_zero, Fin.cases_succ]
      field_simp
      ring
  have h3 : B'.det = 1 / (x 0 + y 0) * (Matrix.of fun i j : Fin n =>
      (x 0 - x i.succ) / (x i.succ + y 0) *
        ((y 0 - y j.succ) / (x 0 + y j.succ) * (1 / (x i.succ + y j.succ)))).det := by
    rw [det_succ_row_zero, Fin.sum_univ_succ]
    simp only [hB', of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    congr 2
  have e1 := det_mul_column (fun i : Fin n => (x 0 - x i.succ) / (x i.succ + y 0))
    (Matrix.of fun i j : Fin n => (y 0 - y j.succ) / (x 0 + y j.succ) * (1 / (x i.succ + y j.succ)))
  have e2 := det_mul_row (fun j : Fin n => (y 0 - y j.succ) / (x 0 + y j.succ))
    (Matrix.of fun i j : Fin n => 1 / (x i.succ + y j.succ))
  simp only [of_apply] at e1 e2
  rw [h1, h2, h3, e1, e2]

/-- The numerator of the formula of size `n + 1` splits into the factors with `i = 0` and the numerator of size `n`. -/
theorem num_succ {n : ℕ} (x y : Fin (n + 1) → K) :
    (∏ j, ∏ i ∈ univ.filter (· < j), (x j - x i) * (y j - y i)) =
      (∏ j : Fin n, (x 0 - x j.succ) * (y 0 - y j.succ)) *
        ∏ j : Fin n, ∏ i ∈ univ.filter (· < j),
          (x j.succ - x i.succ) * (y j.succ - y i.succ) := by
  simp only [prod_filter]
  rw [Fin.prod_univ_succ]
  simp [Fin.prod_univ_succ, Fin.succ_lt_succ_iff]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  ring

/-- The denominator of the formula of size `n + 1` splits in the same way. -/
theorem den_succ {n : ℕ} (x y : Fin (n + 1) → K) :
    (∏ i, ∏ j, (x i + y j)) = (x 0 + y 0) * (∏ j : Fin n, (x 0 + y j.succ)) *
      ((∏ i : Fin n, (x i.succ + y 0)) * ∏ i : Fin n, ∏ j : Fin n, (x i.succ + y j.succ)) := by
  simp only [Fin.prod_univ_succ, prod_mul_distrib]
  ring

/-- Cauchy's determinant over a field, when no `x i + y j` is zero. -/
theorem det_cauchy : ∀ (n : ℕ) (x y : Fin n → K), (∀ i j, x i + y j ≠ 0) →
    (Matrix.of fun i j : Fin n => 1 / (x i + y j)).det =
      (∏ j, ∏ i ∈ univ.filter (· < j), (x j - x i) * (y j - y i)) / ∏ i, ∏ j, (x i + y j)
  | 0, x, y, _ => by simp
  | n + 1, x, y, h => by
    have ih := det_cauchy n (fun i => x i.succ) (fun j => y j.succ) (fun i j => h _ _)
    rw [det_step x y h, ih, num_succ, den_succ]
    have hQ : ∏ i : Fin n, ∏ j : Fin n, (x i.succ + y j.succ) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => h _ _
    have hc : ∏ i : Fin n, (x i.succ + y 0) ≠ 0 := prod_ne_zero_iff.2 fun i _ => h _ _
    have hd : ∏ j : Fin n, (x 0 + y j.succ) ≠ 0 := prod_ne_zero_iff.2 fun j _ => h _ _
    have h00 := h 0 0
    rw [prod_div_distrib, prod_div_distrib, prod_mul_distrib]
    field_simp

/-- The solution of exercise 1.2.3-38. -/
theorem solved : statement := fun _ _ n x y h => det_cauchy n x y h

end TAOCP.S1_2_3.Ex38
