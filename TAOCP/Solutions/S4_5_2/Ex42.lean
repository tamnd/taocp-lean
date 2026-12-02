/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_5_2.Ex42

/-! # Exercise 4.5.2-42: a solution -/

namespace TAOCP.S4_5_2.Ex42

open Matrix

/-- The divisibility matrix: the entry `(i, k)` is `1` when `k + 1` divides `i + 1`. -/
def divMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => if ((k : ℕ) + 1) ∣ ((i : ℕ) + 1) then 1 else 0

/-- The diagonal matrix of `φ (k + 1)`. -/
def phiMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal fun k => (Nat.totient ((k : ℕ) + 1) : ℤ)

/-- Shifting the index of a sum over `Fin n`. -/
theorem sum_fin_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k : Fin n, f ((k : ℕ) + 1) = ∑ d ∈ Finset.Icc 1 n, f d := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1)) n, Finset.range_eq_Ico,
    Finset.sum_Ico_add' f 0 n 1]
  rfl

/-- Shifting the index of a product over `Fin n`. -/
theorem prod_fin_shift {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ k : Fin n, f ((k : ℕ) + 1) = ∏ d ∈ Finset.Icc 1 n, f d := by
  rw [Fin.prod_univ_eq_prod_range (fun k => f (k + 1)) n, Finset.range_eq_Ico,
    Finset.prod_Ico_add' f 0 n 1]
  rfl

/-- The gcd matrix is `L D Lᵀ`, by `∑ d ∣ gcd, φ d = gcd`. -/
theorem gcd_matrix_eq (n : ℕ) :
    (Matrix.of fun i j : Fin n => ((Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) : ℕ) : ℤ)) =
      divMat n * phiMat n * (divMat n)ᵀ := by
  ext i j
  have hg : Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) ≤ n :=
    (Nat.gcd_le_left _ (by omega)).trans (by omega)
  have key : ∀ k : ℕ, (if k + 1 ∣ ((j : ℕ) + 1) then
        (if (k + 1) ∣ ((i : ℕ) + 1) then (1 : ℤ) else 0) * (Nat.totient (k + 1) : ℤ) else 0) =
      if (k + 1) ∣ Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) then (Nat.totient (k + 1) : ℤ) else 0 := by
    intro k
    by_cases h1 : (k + 1) ∣ ((i : ℕ) + 1) <;> by_cases h2 : (k + 1) ∣ ((j : ℕ) + 1) <;>
      simp [h1, h2, Nat.dvd_gcd_iff]
  simp only [divMat, phiMat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    mul_one]
  have hs := sum_fin_shift (fun d => if d ∣ Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) then
    (Nat.totient d : ℤ) else 0) n
  rw [Finset.sum_congr rfl (fun (k : Fin n) _ => key (k : ℕ)), hs, ← Finset.sum_filter]
  have hf : (Finset.Icc 1 n).filter (fun d => d ∣ Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1)) =
      (Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1)).divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by positivity⟩
    · rintro ⟨h, hne⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hne), (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h).trans hg⟩, h⟩
  rw [hf]
  exact_mod_cast (Nat.sum_totient _).symm

/-- The divisibility matrix is lower triangular with ones on the diagonal. -/
theorem det_divMat (n : ℕ) : (divMat n).det = 1 := by
  have h : (divMat n).BlockTriangular OrderDual.toDual := by
    intro i k hik
    simp only [divMat, Matrix.of_apply]
    rw [if_neg]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    have : (i : ℕ) < k := by simpa using hik
    omega
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp [divMat]

/-- The solution of exercise 4.5.2-42. -/
theorem solved : statement := by
  intro n
  rw [gcd_matrix_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_divMat, phiMat,
    Matrix.det_diagonal, one_mul, mul_one]
  exact prod_fin_shift (fun k => (Nat.totient k : ℤ)) n

end TAOCP.S4_5_2.Ex42
