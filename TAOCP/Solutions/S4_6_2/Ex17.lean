/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_6_2
import TAOCP.Problems.S4_6_2.Ex17

/-!
# Solution of Exercise 4.6.2-17

An element of positive order is nonzero, so the elements of order `f` are the units of order `f`.
The group of units is cyclic of order `168`. In a cyclic group of order `N` there are `φ(f)`
elements of order `f` for each divisor `f` of `N` (`IsCyclic.card_orderOf_eq_totient`), and the
order of every element divides `N`.
-/

namespace TAOCP.S4_6_2.Ex17

/-- An element of a field of positive order is a unit of the same order. -/
theorem card_orderOf_eq {F : Type} [Field F] {f : ℕ} (hf : 1 ≤ f) :
    Nat.card {a : F // orderOf a = f} = Nat.card {u : Fˣ // orderOf u = f} := by
  have hne : ∀ a : F, orderOf a = f → a ≠ 0 := by
    rintro a ha rfl
    have h0 : orderOf (0 : F) = 0 :=
      orderOf_eq_zero_iff'.2 fun n hn => by rw [zero_pow hn.ne']; exact zero_ne_one
    omega
  symm
  apply Nat.card_congr
  exact
    { toFun := fun u => ⟨u.1, by rw [orderOf_units]; exact u.2⟩
      invFun := fun a => ⟨Units.mk0 a.1 (hne a.1 a.2), by
        rw [← orderOf_units, Units.val_mk0]; exact a.2⟩
      left_inv := fun u => by ext; rfl
      right_inv := fun a => by ext; rfl }

theorem solved : statement := by
  classical
  intro F _ _ hF f hf _
  rw [card_orderOf_eq hf, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hU : Fintype.card Fˣ = 168 := by rw [Fintype.card_units, hF]; norm_num
  split_ifs with hd
  · rw [← hU] at hd
    exact IsCyclic.card_orderOf_eq_totient hd
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ hu
    apply hd
    rw [← hU, ← hu]
    exact orderOf_dvd_card

end TAOCP.S4_6_2.Ex17
