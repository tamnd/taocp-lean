/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V1.S1_2_6
import TAOCP.Problems.S1_2_6.Ex24
import TAOCP.Solutions.S1_2_6.Basic
import TAOCP.Solutions.S1_2_6.Ex22
import TAOCP.Solutions.S1_2_6.Ex23

/-! # Exercise 1.2.6-24: a solution

By induction on `n`. Exercise 22 gives Eq. (26) for `s = n - 1 - r + n t`. Exercise 23, with the case `n - 1` from the induction, moves from `s` to `s + 1`. So Eq. (26) holds for the infinitely many values `s = n - 1 - r + n t + m`, `m` natural. Both sides are polynomials in `s`, so they are equal for every `s`.
-/

namespace TAOCP.S1_2_6.Ex24

open Polynomial

/-- A real function is given by a polynomial. -/
def IsPolyFun (f : ℝ → ℝ) : Prop := ∃ p : ℝ[X], ∀ s, f s = p.eval s

theorem IsPolyFun.const (c : ℝ) : IsPolyFun (fun _ => c) := ⟨C c, fun s => by simp⟩

theorem IsPolyFun.add {f g : ℝ → ℝ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun (fun s => f s + g s) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun s => by simp [hp, hq]⟩

theorem IsPolyFun.sub {f g : ℝ → ℝ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun (fun s => f s - g s) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun s => by simp [hp, hq]⟩

theorem IsPolyFun.mul {f g : ℝ → ℝ} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun (fun s => f s * g s) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun s => by simp [hp, hq]⟩

theorem IsPolyFun.sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i ∈ S, IsPolyFun (f i)) :
    IsPolyFun (fun s => ∑ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun s => by simp⟩
  | insert a S ha ih =>
    have := (h a (Finset.mem_insert_self a S)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    simpa [Finset.sum_insert ha] using this

/-- `s ↦ C(s + c, j)` is a polynomial in `s`. -/
theorem isPolyFun_binom (c : ℝ) (j : ℤ) : IsPolyFun (fun s => binom (s + c) j) := by
  rcases lt_or_ge j 0 with hj | hj
  · exact ⟨0, fun s => by simp [binom_of_neg _ hj]⟩
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    refine ⟨C ((i.factorial : ℝ)⁻¹) * (descPochhammer ℝ i).comp (X + C c), fun s => ?_⟩
    beta_reduce
    rw [binom_natCast_right]
    simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X]
    ring

/-- A polynomial function that vanishes at `s₀ + m` for every natural `m` is zero. -/
theorem IsPolyFun.eq_zero {f : ℝ → ℝ} (hf : IsPolyFun f) (s₀ : ℝ) (h : ∀ m : ℕ, f (s₀ + m) = 0) :
    ∀ s, f s = 0 := by
  obtain ⟨p, hp⟩ := hf
  have hp0 : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => s₀ + m) ?_ ?_
    · intro a b hab
      simpa using hab
    · intro m
      simp only [Set.mem_setOf_eq, IsRoot.def, ← hp, h m]
  intro s
  rw [hp, hp0, eval_zero]

/-- The factor `term r t k` is zero for `k < 0`. -/
theorem term_of_neg (r t : ℝ) {k : ℤ} (hk : k < 0) : term r t k = 0 := by
  rw [term, if_neg (by omega), binom_of_neg _ (by omega : k - 1 < 0), mul_zero]

/-- The left side of Eq. (26) is a polynomial in `s`. -/
theorem isPolyFun_rothe (r t : ℝ) (n : ℕ) : IsPolyFun (fun s => rothe r s t n) := by
  have e : (fun s => rothe r s t n) = fun s => ∑ k ∈ Finset.range (n + 1),
      term r t k * binom (s + -(t * ((n : ℝ) - k))) ((n : ℤ) - k) := by
    funext s
    unfold rothe
    rw [finsum_int_eq_sum_range _ n]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← sub_eq_add_neg]
      push_cast
      rfl
    · intro k hk
      rw [term_of_neg r t hk, zero_mul]
    · intro k hk
      rw [binom_of_neg _ (by omega), mul_zero]
  rw [e]
  exact IsPolyFun.sum _ _ (fun k _ => (IsPolyFun.const _).mul (isPolyFun_binom _ _))

/-- Eq. (26) for a natural `n`. -/
theorem eq26_nat : ∀ (N : ℕ) (r s t : ℝ), rothe r s t N = binom (r + s - t * N) N := by
  intro N
  induction N with
  | zero =>
    intro r s t
    unfold rothe
    rw [finsum_eq_single _ 0 (fun k hk => ?_)]
    · simp [term, binom_zero_right]
    · rcases lt_or_gt_of_ne hk with h | h
      · rw [term_of_neg r t h, zero_mul]
      · rw [binom_of_neg _ (by push_cast; omega), mul_zero]
  | succ N ih =>
    intro r s t
    have hpoly : IsPolyFun (fun s => rothe r s t ((N + 1 : ℕ) : ℤ) -
        binom (s + (r - t * (((N + 1 : ℕ) : ℤ) : ℝ))) ((N + 1 : ℕ) : ℤ)) :=
      (isPolyFun_rothe r t (N + 1)).sub (isPolyFun_binom _ _)
    set s₀ : ℝ := (((N + 1 : ℕ) : ℤ) : ℝ) - 1 - r + (((N + 1 : ℕ) : ℤ) : ℝ) * t with hs₀
    have hm : ∀ m : ℕ, rothe r (s₀ + m) t ((N + 1 : ℕ) : ℤ) -
        binom ((s₀ + m) + (r - t * (((N + 1 : ℕ) : ℤ) : ℝ))) ((N + 1 : ℕ) : ℤ) = 0 := by
      intro m
      rw [sub_eq_zero, show (s₀ + m) + (r - t * (((N + 1 : ℕ) : ℤ) : ℝ)) =
        r + (s₀ + m) - t * (((N + 1 : ℕ) : ℤ) : ℝ) by ring]
      induction m with
      | zero =>
        rw [Nat.cast_zero, add_zero]
        exact Ex22.solved r t ((N + 1 : ℕ) : ℤ)
      | succ m ihm =>
        have hprev := ih r (s₀ + m - t) t
        have e1 : ((N + 1 : ℕ) : ℤ) - 1 = ((N : ℕ) : ℤ) := by push_cast; ring
        have h23 := Ex23.solved r (s₀ + m) t ((N + 1 : ℕ) : ℤ) ihm (by
          rw [e1]
          have e2 : r + (s₀ + m - t) - t * (((N : ℕ) : ℤ) : ℝ) =
              r + (s₀ + ↑m - t) - t * (N : ℝ) := by push_cast; ring
          rw [e2]
          exact hprev)
        push_cast at h23 ⊢
        rw [show s₀ + ((m : ℝ) + 1) = s₀ + m + 1 by ring]
        exact h23
    have h := hpoly.eq_zero s₀ hm s
    beta_reduce at h
    rw [sub_eq_zero] at h
    rw [h]
    congr 1
    push_cast
    ring

/-- The solution of exercise 1.2.6-24. -/
theorem solved : statement := by
  intro r s t n
  rcases lt_or_ge n 0 with hn | hn
  · rw [binom_of_neg _ hn]
    unfold rothe
    refine finsum_eq_zero_of_forall_eq_zero (fun k => ?_)
    by_cases hk : k < 0
    · rw [term_of_neg r t hk, zero_mul]
    · rw [binom_of_neg _ (by omega : n - k < 0), mul_zero]
  · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have := eq26_nat N r s t
    push_cast at this ⊢
    exact this

end TAOCP.S1_2_6.Ex24
