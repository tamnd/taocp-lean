/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S6_5.Ex9

namespace TAOCP.S6_5.Ex9

open Finset

variable {n : ℕ}

/-- The three members of a triple differ at its place `k`, so a triple has three members. -/
theorem card_of_isTriple {T : Finset (Fin n → ZMod 3)} (hT : IsTriple T) : T.card = 3 := by
  obtain ⟨k, u, v, w, rfl, -, hu, hv, hw, -⟩ := hT
  refine card_eq_three.2 ⟨u, v, w, ?_, ?_, ?_, rfl⟩
  · intro h; have := congrFun h k; rw [hu, hv] at this; exact absurd this (by decide)
  · intro h; have := congrFun h k; rw [hu, hw] at this; exact absurd this (by decide)
  · intro h; have := congrFun h k; rw [hv, hw] at this; exact absurd this (by decide)

/-- The three members of a triple sum to `0` in every place. -/
theorem sum_of_isTriple {T : Finset (Fin n → ZMod 3)} (hT : IsTriple T) :
    ∃ u v w : Fin n → ZMod 3, T = {u, v, w} ∧ u + v + w = 0 := by
  obtain ⟨k, u, v, w, rfl, hp, hu, hv, hw, hs⟩ := hT
  refine ⟨u, v, w, rfl, funext fun i => ?_⟩
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases lt_trichotomy i k with h | rfl | h
  · obtain ⟨h1, h2⟩ := hp i h
    rw [h1, h2]
    generalize w i = a
    revert a
    decide
  · rw [hu, hv, hw]
    try decide
  · exact hs i h

/-- A triple through two distinct objects `x` and `y` is `{x, y, -x-y}`. -/
theorem eq_of_isTriple {T : Finset (Fin n → ZMod 3)} (hT : IsTriple T) {x y : Fin n → ZMod 3}
    (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) : T = {x, y, -x - y} := by
  have hc := card_of_isTriple hT
  obtain ⟨u, v, w, rfl, s⟩ := sum_of_isTriple hT
  have key : -x - y ∈ ({u, v, w} : Finset (Fin n → ZMod 3)) := by
    simp only [mem_insert, mem_singleton] at hx hy ⊢
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | (left; linear_combination -1 * s)
      | (right; left; linear_combination -1 * s)
      | (right; right; linear_combination -1 * s)
  have hsub : ({x, y, -x - y} : Finset (Fin n → ZMod 3)) ⊆ {u, v, w} := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact key
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hne : ∀ a b : Fin n → ZMod 3, a ≠ b → -a - b ≠ a := by
    intro a b hab h
    apply hab
    funext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.neg_apply] at hi
    linear_combination hi + a i * h3
  have hxz : x ≠ -x - y := fun h => hne x y hxy h.symm
  have hyz : y ≠ -x - y := fun h =>
    hne y x (Ne.symm hxy) (by rw [show -y - x = -x - y by abel]; exact h.symm)
  have hc' : ({x, y, -x - y} : Finset (Fin n → ZMod 3)).card = 3 :=
    card_eq_three.2 ⟨x, y, -x - y, hxy, hxz, hyz, rfl⟩
  exact (eq_of_subset_of_card_le hsub (hc.trans hc'.symm).le).symm

/-- Three objects that sum to `0`, agree before place `k`, and have digits `0` and `1` there form a triple. -/
theorem mk_isTriple (k : Fin n) (a b c : Fin n → ZMod 3) (hs : a + b + c = 0)
    (hp : ∀ i, i < k → a i = b i ∧ b i = c i) (ha : a k = 0) (hb : b k = 1) :
    IsTriple ({a, b, c} : Finset (Fin n → ZMod 3)) := by
  have key : ∀ t : ZMod 3, 0 + 1 + t = 0 → t = 2 := by decide
  have hck := congrFun hs k
  simp only [Pi.add_apply, Pi.zero_apply, ha, hb] at hck
  refine ⟨k, a, b, c, rfl, hp, ha, hb, key _ hck, fun i _ => ?_⟩
  have := congrFun hs i
  simpa using this

/-- Two distinct objects lie in a triple. -/
theorem exists_isTriple {x y : Fin n → ZMod 3} (hxy : x ≠ y) :
    IsTriple ({x, y, -x - y} : Finset (Fin n → ZMod 3)) := by
  set z := -x - y with hz
  have hD : (univ.filter (fun i => x i ≠ y i)).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  set k := (univ.filter (fun i => x i ≠ y i)).min' hD
  have hk : x k ≠ y k := (mem_filter.1 (min'_mem _ hD)).2
  have hpre : ∀ i, i < k → x i = y i ∧ y i = z i := by
    intro i hi
    have hxy' : x i = y i := by
      by_contra h
      exact absurd (min'_le _ i (mem_filter.2 ⟨mem_univ _, h⟩)) (not_le.2 hi)
    refine ⟨hxy', ?_⟩
    simp only [hz, Pi.sub_apply, Pi.neg_apply, hxy']
    generalize y i = a
    revert a
    decide
  have hsum : x + y + z = 0 := by rw [hz]; abel
  have hzk : z k = -x k - y k := by simp [hz]
  have hcases : ∀ a b : ZMod 3, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨
      (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
  rcases hcases _ _ hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mk_isTriple k x y z hsum (fun i hi => hpre i hi) h1 h2
  · have := mk_isTriple k y x z (by rw [← hsum]; abel)
      (fun i hi => by have := hpre i hi; simp [this.1, this.2]) h2 h1
    rwa [show ({y, x, z} : Finset (Fin n → ZMod 3)) = {x, y, z} by ext; simp only [mem_insert, mem_singleton]; tauto] at this
  · have := mk_isTriple k x z y (by rw [← hsum]; abel)
      (fun i hi => by have := hpre i hi; simp [this.1, this.2]) h1
      (by rw [hzk, h1, h2]; try decide)
    rwa [show ({x, z, y} : Finset (Fin n → ZMod 3)) = {x, y, z} by ext; simp only [mem_insert, mem_singleton]; tauto] at this
  · have := mk_isTriple k y z x (by rw [← hsum]; abel)
      (fun i hi => by have := hpre i hi; simp [this.1, this.2]) h2
      (by rw [hzk, h1, h2]; try decide)
    rwa [show ({y, z, x} : Finset (Fin n → ZMod 3)) = {x, y, z} by ext; simp only [mem_insert, mem_singleton]; tauto] at this
  · have := mk_isTriple k z x y (by rw [← hsum]; abel)
      (fun i hi => by have := hpre i hi; simp [this.1, this.2])
      (by rw [hzk, h1, h2]; try decide) h1
    rwa [show ({z, x, y} : Finset (Fin n → ZMod 3)) = {x, y, z} by ext; simp only [mem_insert, mem_singleton]; tauto] at this
  · have := mk_isTriple k z y x (by rw [← hsum]; abel)
      (fun i hi => by have := hpre i hi; simp [this.1, this.2])
      (by rw [hzk, h1, h2]; try decide) h2
    rwa [show ({z, y, x} : Finset (Fin n → ZMod 3)) = {x, y, z} by ext; simp only [mem_insert, mem_singleton]; tauto] at this

theorem solved : statement := by
  intro n
  refine ⟨fun T hT => card_of_isTriple hT, fun x y hxy => ?_⟩
  refine ⟨{x, y, -x - y}, ⟨exists_isTriple hxy, by simp, by simp⟩, ?_⟩
  rintro T ⟨hT, hx, hy⟩
  exact eq_of_isTriple hT hx hy hxy

end TAOCP.S6_5.Ex9
