/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S1_2_3.Ex36

/-! # Exercise 1.2.3-36: a solution -/

namespace TAOCP.S1_2_3.Ex36

/-- A ring homomorphism maps the combinatorial matrix to the combinatorial matrix of the images. -/
theorem map_comb {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ) (x y : A) :
    f.mapMatrix (comb A n x y) = comb B n (f x) (f y) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, comb, map_add, apply_ite f, map_zero]

/-- The formula over a field, for `x ≠ 0`. -/
theorem det_comb_field (K : Type) [Field K] (n : ℕ) (hn : 1 ≤ n) (x y : K) (hx : x ≠ 0) :
    (comb K n x y).det = x ^ (n - 1) * (x + n * y) := by
  have h : comb K n x y = x • (1 + Matrix.replicateCol Unit (fun _ : Fin n => x⁻¹ * y) *
      Matrix.replicateRow Unit (fun _ : Fin n => (1 : K))) := by
    ext i j
    simp only [comb, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique,
      Finset.sum_singleton, smul_eq_mul]
    split_ifs <;> field_simp <;> ring
  rw [h, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Fintype.card_fin, dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- The solution of exercise 1.2.3-36. -/
theorem solved : statement := by
  intro R _ n x y hn
  let P := MvPolynomial (Fin 2) ℤ
  let K := FractionRing P
  let φ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![x, y]
  have hX : ∀ i : Fin 2, algebraMap P K (MvPolynomial.X i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective P K)).2 (MvPolynomial.X_ne_zero i)
  have hP : (comb P n (MvPolynomial.X 0) (MvPolynomial.X 1)).det =
      MvPolynomial.X 0 ^ (n - 1) * (MvPolynomial.X 0 + ((n : ℕ) : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1) := by
    apply IsFractionRing.injective P K
    have h := det_comb_field K n hn (algebraMap P K (MvPolynomial.X 0))
      (algebraMap P K (MvPolynomial.X 1)) (hX 0)
    rw [← map_comb (algebraMap P K), ← RingHom.map_det] at h
    rw [h]
    simp
  have h2 := congrArg φ hP
  rw [RingHom.map_det, map_comb] at h2
  have e0 : φ (MvPolynomial.X 0) = x := (MvPolynomial.eval₂Hom_X' (Int.castRingHom R) ![x, y] 0).trans rfl
  have e1 : φ (MvPolynomial.X 1) = y :=
    (MvPolynomial.eval₂Hom_X' (Int.castRingHom R) ![x, y] 1).trans rfl
  simp only [map_mul, map_add, map_pow, map_natCast, e0, e1] at h2
  exact h2

end TAOCP.S1_2_3.Ex36
