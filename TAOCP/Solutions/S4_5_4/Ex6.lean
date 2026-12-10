/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S4_5_4.Ex6

/-! # Exercise 4.5.4-6: a solution

Work modulo `p` with `n = N mod p ≠ 0`. The pairs `(x, y)` with
`x^2 = y^2 + n` correspond to the nonzero `u` through `u = x + y`, since then
`x - y = n/u`; so there are `p - 1` of them. For a fixed `x`, the number of
such `y` is 2, or 1 when `x^2 = n` (then `y = 0`), or 0 when `x` does not
count. Hence `p - 1 = 2c - r`, where `r` is the number of square roots of
`n`, which is 0 or 2.
-/

namespace TAOCP.S4_5_4.Ex6

open Finset

section Count

variable {p : ℕ} [Fact p.Prime]

theorem two_ne_zero' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

theorem eq_zero_of_eq_neg (hp2 : p ≠ 2) {y : ZMod p} (h : y = -y) : y = 0 := by
  have h2 : (2 : ZMod p) * y = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h (two_ne_zero' hp2)
  · exact h

variable [NeZero p]

/-- The square roots of `z^2` are `z` and `-z`, which differ unless `z = 0`. -/
theorem card_sq_eq (hp2 : p ≠ 2) (z : ZMod p) :
    (univ.filter (fun y : ZMod p => y ^ 2 = z ^ 2)).card = if z = 0 then 1 else 2 := by
  have e : univ.filter (fun y : ZMod p => y ^ 2 = z ^ 2) = {z, -z} := by
    ext y
    simp [sq_eq_sq_iff_eq_or_eq_neg]
  rw [e]
  split_ifs with hz
  · subst hz
    simp
  · exact card_pair_eq_two_iff.mpr fun h => hz (eq_zero_of_eq_neg hp2 h)

/-- The number of `y` with `x^2 = y^2 + n`, plus one when `x^2 = n`, is 2 or 0
according as some `y` exists. -/
theorem fiber_add (hp2 : p ≠ 2) (n x : ZMod p) :
    (univ.filter (fun y : ZMod p => x ^ 2 = y ^ 2 + n)).card + (if x ^ 2 = n then 1 else 0) =
      2 * (if ∃ y : ZMod p, x ^ 2 = y ^ 2 + n then 1 else 0) := by
  by_cases h : ∃ y : ZMod p, x ^ 2 = y ^ 2 + n
  · obtain ⟨z, hz⟩ := h
    rw [ite_eq_left (show ∃ y : ZMod p, x ^ 2 = y ^ 2 + n from ⟨z, hz⟩)]
    have e : univ.filter (fun y : ZMod p => x ^ 2 = y ^ 2 + n) =
        univ.filter (fun y : ZMod p => y ^ 2 = z ^ 2) := by
      ext y
      simp only [mem_filter, mem_univ, true_and]
      constructor <;> intro h <;> linear_combination hz - h
    rw [e, card_sq_eq hp2]
    by_cases hz0 : z = 0
    · subst hz0
      rw [ite_eq_left rfl, ite_eq_left (show x ^ 2 = n by rw [hz]; ring)]
    · rw [ite_eq_right hz0, ite_eq_right]
      intro hx
      apply hz0
      have h0 : z ^ 2 = 0 := by linear_combination hx - hz
      exact (pow_eq_zero_iff (by norm_num)).mp h0
  · have hx : ¬ x ^ 2 = n := fun hx => h ⟨0, by rw [hx]; ring⟩
    rw [ite_eq_right h, ite_eq_right hx, add_zero, mul_zero,
      card_eq_zero, filter_eq_empty_iff]
    exact fun y _ hy => h ⟨y, hy⟩

/-- A nonzero `n` has 0 or 2 square roots. -/
theorem card_roots (hp2 : p ≠ 2) {n : ZMod p} (hn : n ≠ 0) :
    (univ.filter (fun x : ZMod p => x ^ 2 = n)).card = 0 ∨
      (univ.filter (fun x : ZMod p => x ^ 2 = n)).card = 2 := by
  by_cases h : ∃ z : ZMod p, z ^ 2 = n
  · obtain ⟨z, rfl⟩ := h
    right
    rw [card_sq_eq hp2, ite_eq_right]
    rintro rfl
    exact hn (by ring)
  · left
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun x _ hx => h ⟨x, hx⟩

/-- There are `p - 1` pairs `(x, y)` with `x^2 = y^2 + n`. -/
theorem card_pairs (hp2 : p ≠ 2) {n : ZMod p} (hn : n ≠ 0) :
    (univ.filter (fun xy : ZMod p × ZMod p => xy.1 ^ 2 = xy.2 ^ 2 + n)).card = p - 1 := by
  have h2 := two_ne_zero' hp2
  have hu : (univ.filter (fun u : ZMod p => u ≠ 0)).card = p - 1 := by
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have hs : ∀ xy : ZMod p × ZMod p, xy.1 ^ 2 = xy.2 ^ 2 + n → xy.1 + xy.2 ≠ 0 := by
    intro xy hxy h0
    apply hn
    linear_combination -hxy + (xy.1 - xy.2) * h0
  rw [← hu]
  apply card_nbij' (fun xy => xy.1 + xy.2) (fun u => ((u + n / u) / 2, (u - n / u) / 2))
  · intro xy hxy
    rw [mem_coe, mem_filter] at hxy
    rw [mem_coe, mem_filter]
    exact ⟨mem_univ _, hs xy hxy.2⟩
  · intro u hu
    rw [mem_coe, mem_filter] at hu
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hu0 := hu.2
    field_simp
    ring
  · intro xy hxy
    rw [mem_coe, mem_filter] at hxy
    have hne := hs xy hxy.2
    have e : n / (xy.1 + xy.2) = xy.1 - xy.2 := by
      rw [div_eq_iff hne]
      linear_combination -hxy.2
    dsimp only
    rw [e]
    ext
    · dsimp only
      rw [div_eq_iff h2]
      ring
    · dsimp only
      rw [div_eq_iff h2]
      ring
  · intro u _
    dsimp only
    rw [← add_div, div_eq_iff h2]
    ring

end Count

/-- The solution of exercise 4.5.4-6. -/
theorem solved : statement := by
  intro p N hp hp2 hpN
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hn : (N : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpN
  have hc : ((Finset.range p).filter (fun x => ∃ y < p, x ^ 2 % p = (y ^ 2 + N) % p)).card =
      (univ.filter (fun x : ZMod p => ∃ y : ZMod p, x ^ 2 = y ^ 2 + (N : ZMod p))).card := by
    apply card_nbij' (fun x : ℕ => (x : ZMod p)) (fun x : ZMod p => x.val)
    · intro x hx
      rw [mem_coe, mem_filter] at hx
      rw [mem_coe, mem_filter]
      obtain ⟨y, -, hy⟩ := hx.2
      refine ⟨mem_univ _, (y : ZMod p), ?_⟩
      have h' := (ZMod.natCast_eq_natCast_iff' (x ^ 2) (y ^ 2 + N) p).mpr hy
      push_cast at h'
      exact h'
    · intro x hx
      rw [mem_coe, mem_filter] at hx
      rw [mem_coe, mem_filter]
      obtain ⟨y, hy⟩ := hx.2
      refine ⟨mem_range.mpr (ZMod.val_lt x), y.val, ZMod.val_lt y, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact hy
    · intro x hx
      rw [mem_coe, mem_filter, mem_range] at hx
      exact ZMod.val_cast_of_lt hx.1
    · intro x _
      exact ZMod.natCast_zmod_val x
  rw [hc]
  have hsum : p - 1 = ∑ x : ZMod p,
      (univ.filter (fun y : ZMod p => x ^ 2 = y ^ 2 + (N : ZMod p))).card := by
    rw [← card_pairs hp2 hn, card_filter, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [card_filter]
  have hR := card_filter (fun x : ZMod p => x ^ 2 = (N : ZMod p)) univ
  have hS := card_filter (fun x : ZMod p => ∃ y : ZMod p, x ^ 2 = y ^ 2 + (N : ZMod p)) univ
  have key : p - 1 + (univ.filter (fun x : ZMod p => x ^ 2 = (N : ZMod p))).card =
      2 * (univ.filter (fun x : ZMod p => ∃ y : ZMod p, x ^ 2 = y ^ 2 + (N : ZMod p))).card := by
    rw [hR, hS, hsum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun x _ => fiber_add hp2 _ x
  have h2 := hp.two_le
  rcases card_roots hp2 hn with h | h <;> rw [h] at key <;> omega

end TAOCP.S4_5_4.Ex6
