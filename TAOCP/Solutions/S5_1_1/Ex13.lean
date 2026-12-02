/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S5_1_1.Ex13

/-! # Exercise 5.1.1-13: a solution -/

namespace TAOCP.S5_1_1.Ex13

open TAOCP.S5_1_1 Finset

/-- Exactly one residue class representative lies in `Fin m`. -/
theorem card_fin_modEq (m k : ℕ) (hm : 0 < m) (hk : k = m) (c : ℤ) :
    #(univ.filter fun a : Fin k => (a : ℤ) ≡ c [ZMOD m]) = 1 := by
  subst hk
  rw [card_eq_one]
  have h0 : 0 ≤ c % k := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
  have h1 : c % k < k := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
  refine ⟨⟨(c % k).toNat, by omega⟩, ?_⟩
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  have : (a : ℤ) % k = a := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a.isLt)
  rw [Int.ModEq, this]
  constructor
  · intro h
    apply Fin.ext
    show (a : ℕ) = (c % k).toNat
    omega
  · intro h
    rw [h]
    show (((c % k).toNat : ℕ) : ℤ) = c % k
    omega

/-- The solution of exercise 5.1.1-13. -/
theorem solved : statement := by
  intro n m t hm1 hmn
  have hi0 : n - m < n := by omega
  set i0 : Fin n := ⟨n - m, hi0⟩ with hi0def
  let e := Equiv.piSplitAt i0 (fun j : Fin n => Fin (n - j))
  have hdim : n - (i0 : ℕ) = m := by simp [hi0def]; omega
  -- pass to the box of inversion tables
  have key := sum_perm_eq_sum_box (n := n)
    (fun b : (∀ j : Fin n, Fin (n - j)) =>
      if (((∑ j, (b j : ℕ) : ℕ) : ℤ) ≡ t [ZMOD m]) then (1 : ℕ) else 0)
  have h1 : #(univ.filter fun σ : Equiv.Perm (Fin n) => (inv σ : ℤ) ≡ t [ZMOD m]) =
      ∑ b : (∀ j : Fin n, Fin (n - j)),
        if (((∑ j, (b j : ℕ) : ℕ) : ℤ) ≡ t [ZMOD m]) then (1 : ℕ) else 0 := by
    rw [card_filter, ← key]
    refine sum_congr rfl fun σ _ => ?_
    have : inv σ = ∑ j, (invTableFin σ j : ℕ) := inv_eq_sum_invTable σ
    rw [this]
  -- split off the coordinate `i0`
  have hsum : ∀ b : (∀ j : Fin n, Fin (n - j)), (∑ j, (b j : ℕ)) =
      ((e b).1 : ℕ) + ∑ j : { j // j ≠ i0 }, (((e b).2 j : Fin (n - j)) : ℕ) := by
    intro b
    simpa [e] using Fintype.sum_eq_add_sum_subtype_ne (fun j => (b j : ℕ)) i0
  have h2 : ∑ b : (∀ j : Fin n, Fin (n - j)),
        (if (((∑ j, (b j : ℕ) : ℕ) : ℤ) ≡ t [ZMOD m]) then (1 : ℕ) else 0) =
      ∑ r : (∀ j : { j // j ≠ i0 }, Fin (n - j)),
        #(univ.filter fun a : Fin (n - i0) =>
          (a : ℤ) ≡ t - ((∑ j : { j // j ≠ i0 }, ((r j : Fin (n - j)) : ℕ) : ℕ) : ℤ) [ZMOD m]) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun r _ => ?_
    rw [card_filter]
    refine sum_congr rfl fun a _ => ?_
    have := hsum (e.symm (a, r))
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    push_cast
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      have := Int.ModEq.add_right (-(((∑ j : { j // j ≠ i0 }, ((r j : Fin (n - j)) : ℕ) : ℕ) : ℤ))) h
      simpa [sub_eq_add_neg] using this
    · intro h
      have := Int.ModEq.add_right ((((∑ j : { j // j ≠ i0 }, ((r j : Fin (n - j)) : ℕ) : ℕ) : ℤ))) h
      simpa using this
  have h3 : ∑ r : (∀ j : { j // j ≠ i0 }, Fin (n - j)),
        #(univ.filter fun a : Fin (n - i0) =>
          (a : ℤ) ≡ t - ((∑ j : { j // j ≠ i0 }, ((r j : Fin (n - j)) : ℕ) : ℕ) : ℤ) [ZMOD m]) =
      Fintype.card (∀ j : { j // j ≠ i0 }, Fin (n - j)) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones]
    exact sum_congr rfl fun r _ => card_fin_modEq m _ (by omega) hdim _
  have hcard : Fintype.card (∀ j : Fin n, Fin (n - j)) =
      m * Fintype.card (∀ j : { j // j ≠ i0 }, Fin (n - j)) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, hdim]
  rw [h1, h2, h3, ← card_box (n := n), hcard]

end TAOCP.S5_1_1.Ex13
