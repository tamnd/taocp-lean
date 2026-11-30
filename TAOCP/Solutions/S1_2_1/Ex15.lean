/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

import TAOCP.Problems.S1_2_1.Ex15

/-! # Exercise 1.2.1-15: a solution -/

namespace TAOCP.S1_2_1.Ex15

theorem wo_irrefl {S : Type} {r : S → S → Prop} (h : Trichotomous' r) (a : S) : ¬r a a := by
  rcases h a a with ⟨_, h2, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩
  · exact absurd rfl h2
  · exact h1
  · exact absurd rfl h2

theorem wo_asymm {S : Type} {r : S → S → Prop} (h : Trichotomous' r) {a b : S} (hab : r a b) :
    ¬r b a := by
  rcases h a b with ⟨_, _, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
  · exact h3
  · exact absurd hab h1
  · exact absurd hab h1

/-- A relation given by a injective rank in `ℕ` is a well-ordering. -/
theorem wo_of_key {S : Type} (r : S → S → Prop) (k : S → ℕ) (hk : Function.Injective k)
    (h : ∀ x y, r x y ↔ k x < k y) : IsWellOrdering r := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hxy hyz
    rw [h] at *
    omega
  · intro x y
    rcases lt_trichotomy (k x) (k y) with h1 | h1 | h1
    · left
      refine ⟨(h x y).mpr h1, fun e => by rw [e] at h1; omega, ?_⟩
      rw [h]; omega
    · right; left
      have := hk h1
      refine ⟨?_, this, ?_⟩ <;> rw [h] <;> omega
    · right; right
      refine ⟨?_, fun e => by rw [e] at h1; omega, (h y x).mpr h1⟩
      rw [h]; omega
  · intro A hA
    classical
    have hex : ∃ n, ∃ x ∈ A, k x = n := by
      obtain ⟨a, ha⟩ := hA
      exact ⟨k a, a, ha, rfl⟩
    obtain ⟨x, hx, hxn⟩ := Nat.find_spec hex
    refine ⟨x, hx, fun y hy => ?_⟩
    have : Nat.find hex ≤ k y := Nat.find_min' hex ⟨y, hy, rfl⟩
    rw [← hxn] at this
    rcases this.lt_or_eq with h1 | h1
    · exact Or.inl ((h x y).mpr h1)
    · exact Or.inr (hk h1)

namespace a

/-- Part (a). -/
theorem solved : statement := by
  rintro ⟨_, _, h⟩
  obtain ⟨x, _, hx⟩ := h Set.univ ⟨0, trivial⟩
  rcases hx (x - 1) trivial with h | h <;> omega

end a

namespace b

/-- The rank of an integer in the order `0, -1, 1, -2, 2, ...`. -/
def rank (x : ℤ) : ℕ := (2 * |x| + if 0 < x then 1 else 0).toNat

/-- Part (b). -/
theorem solved : statement := by
  have hiff : ∀ x y : ℤ, answer x y ↔ rank x < rank y := by
    intro x y
    simp only [answer, rank]
    rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
      rcases abs_cases y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> split_ifs <;> omega
  have hinj : Function.Injective rank := by
    intro x y h
    simp only [rank] at h
    rcases abs_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
      rcases abs_cases y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> split_ifs at h <;> omega
  exact wo_of_key answer rank hinj hiff

end b

namespace c

/-- Part (c). -/
theorem solved : statement := by
  unfold statement
  simp only [answer, Bool.false_eq_true, iff_false]
  rintro ⟨_, _, h⟩
  obtain ⟨x, hx, hmin⟩ := h {z : {x : ℝ // 0 ≤ x} | 0 < z.1} ⟨⟨1, by norm_num⟩, by norm_num⟩
  have hx' : 0 < x.1 := hx
  have := hmin ⟨x.1 / 2, by positivity⟩ (by simp only [Set.mem_setOf_eq]; positivity)
  rcases this with h | h
  · simp only at h; linarith
  · have := congrArg Subtype.val h; simp only at this; linarith

end c

namespace d

theorem lex_succ {S : Type} (r : S → S → Prop) (n : ℕ) (x y : Fin (n + 1) → S) :
    lexTuple r (n + 1) x y ↔ r (x 0) (y 0) ∨ (x 0 = y 0 ∧ lexTuple r n (Fin.tail x) (Fin.tail y)) := by
  constructor
  · rintro ⟨k, hk, hr⟩
    cases k using Fin.cases with
    | zero => exact Or.inl hr
    | succ k =>
      refine Or.inr ⟨hk 0 (Fin.succ_pos k), k, ?_, hr⟩
      intro j hj
      exact hk j.succ (Fin.succ_lt_succ_iff.mpr hj)
  · rintro (h | ⟨h0, k, hk, hr⟩)
    · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩
    · refine ⟨k.succ, ?_, hr⟩
      intro j hj
      cases j using Fin.cases with
      | zero => exact h0
      | succ j => exact hk j (Fin.succ_lt_succ_iff.mp hj)

theorem eq_iff_head_tail {S : Type} {n : ℕ} (x y : Fin (n + 1) → S) :
    x = y ↔ x 0 = y 0 ∧ Fin.tail x = Fin.tail y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, ht⟩
    funext j
    cases j using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun ht j

theorem wo_lex {S : Type} (r : S → S → Prop) (hr : IsWellOrdering r) :
    ∀ n : ℕ, IsWellOrdering (lexTuple r n)
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · rintro x y z ⟨k, _⟩; exact k.elim0
    · intro x y
      have : x = y := funext fun j => j.elim0
      right; left
      exact ⟨fun ⟨k, _⟩ => k.elim0, this, fun ⟨k, _⟩ => k.elim0⟩
    · rintro A ⟨a, ha⟩
      exact ⟨a, ha, fun y _ => Or.inr (funext fun j => j.elim0)⟩
  | n + 1 => by
    have ih := wo_lex r hr n
    obtain ⟨t1, t2, t3⟩ := hr
    refine ⟨?_, ?_, ?_⟩
    · intro x y z hxy hyz
      rw [lex_succ] at *
      rcases hxy with h1 | ⟨h1, h2⟩ <;> rcases hyz with h3 | ⟨h3, h4⟩
      · exact Or.inl (t1 _ _ _ h1 h3)
      · exact Or.inl (h3 ▸ h1)
      · exact Or.inl (h1 ▸ h3)
      · exact Or.inr ⟨h1.trans h3, ih.1 _ _ _ h2 h4⟩
    · intro x y
      simp only [lex_succ]
      have heq := eq_iff_head_tail x y
      have heq' := eq_iff_head_tail y x
      rcases t2 (x 0) (y 0) with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
      · left
        refine ⟨Or.inl a1, fun h => a2 (by rw [h]), ?_⟩
        rintro (h | ⟨h, _⟩)
        · exact a3 h
        · exact a2 h.symm
      · rcases ih.2.1 (Fin.tail x) (Fin.tail y) with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩
        · left
          refine ⟨Or.inr ⟨a2, b1⟩, fun h => b2 (by rw [h]), ?_⟩
          rintro (h | ⟨_, h⟩)
          · exact a1 (a2 ▸ h)
          · exact b3 h
        · right; left
          refine ⟨?_, heq.mpr ⟨a2, b2⟩, ?_⟩
          · rintro (h | ⟨_, h⟩)
            · exact a1 h
            · exact b1 h
          · rintro (h | ⟨_, h⟩)
            · exact a1 (a2 ▸ h)
            · exact b3 h
        · right; right
          refine ⟨?_, fun h => b2 (by rw [h]), Or.inr ⟨a2.symm, b3⟩⟩
          rintro (h | ⟨_, h⟩)
          · exact a1 h
          · exact b1 h
      · right; right
        refine ⟨?_, fun h => a2 (by rw [h]), Or.inl a3⟩
        rintro (h | ⟨h, _⟩)
        · exact a1 h
        · exact a2 h
    · rintro A ⟨a, ha⟩
      obtain ⟨s, ⟨x0, hx0, hx0s⟩, hs⟩ := t3 ((fun x : Fin (n + 1) → S => x 0) '' A) ⟨a 0, a, ha, rfl⟩
      obtain ⟨t, ⟨x1, hx1, h1, ht1⟩, ht⟩ := ih.2.2
        {t | ∃ x ∈ A, x 0 = s ∧ Fin.tail x = t} ⟨Fin.tail x0, x0, hx0, hx0s, rfl⟩
      refine ⟨x1, hx1, fun y hy => ?_⟩
      rcases hs (y 0) ⟨y, hy, rfl⟩ with h | h
      · exact Or.inl ((lex_succ r n x1 y).mpr (Or.inl (h1 ▸ h)))
      · rcases ht (Fin.tail y) ⟨y, hy, h.symm, rfl⟩ with h' | h'
        · exact Or.inl ((lex_succ r n x1 y).mpr (Or.inr ⟨h1.trans h, ht1 ▸ h'⟩))
        · exact Or.inr ((eq_iff_head_tail x1 y).mpr ⟨h1.trans h, ht1 ▸ h'⟩)

/-- Part (d). -/
theorem solved : statement := by
  unfold statement
  simp only [answer, iff_true]
  intro S r hr n _
  exact wo_lex r hr n

end d

namespace e

theorem get_seq (k i : ℕ) : (List.replicate k 0 ++ [1])[i]? =
    if i < k then some 0 else if i = k then some 1 else none := by
  rcases lt_trichotomy i k with h | h | h
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [List.getElem?_replicate, h]
  · subst h; simp
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    rw [if_neg (by omega)]
    by_cases hi : i = k
    · omega
    · rw [if_neg hi]
      simp
      omega

theorem wo_nat : IsWellOrdering (fun x y : ℕ => x < y) :=
  wo_of_key _ id Function.injective_id fun _ _ => Iff.rfl

/-- Part (e). -/
theorem solved : statement := by
  unfold statement
  simp only [answer, Bool.false_eq_true, iff_false]
  intro h
  have hw := (h ℕ (fun x y => x < y) wo_nat).2.2
  let seq : ℕ → {l : List ℕ // l ≠ []} := fun k => ⟨List.replicate k 0 ++ [1], by simp⟩
  obtain ⟨x, ⟨k, hk⟩, hmin⟩ := hw {l | ∃ k, l = seq k} ⟨seq 0, 0, rfl⟩
  subst hk
  rcases hmin (seq (k + 1)) ⟨k + 1, rfl⟩ with h | h
  · rcases h with ⟨j, _, _, hprev, u, v, hu, hv, huv⟩ | ⟨_, hall⟩
    · simp only [seq, get_seq] at hu hv hprev
      by_cases h1 : j < k
      · rw [if_pos h1] at hu
        rw [if_pos (by omega)] at hv
        simp at hu hv
        omega
      · by_cases h2 : j = k
        · subst h2
          rw [if_neg h1, if_pos rfl] at hu
          rw [if_pos (by omega)] at hv
          simp at hu hv
          omega
        · have := hprev k (by omega)
          rw [if_neg (by omega), if_pos rfl, if_pos (by omega)] at this
          simp at this
    · simp only [seq, get_seq] at hall
      have := hall k (by simp)
      simp at this
  · have := congrArg (fun l : {l : List ℕ // l ≠ []} => l.1.length) h
    simp [seq] at this

end e

namespace f

/-- Part (f). -/
theorem solved : statement := by
  intro S r
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨m, ⟨j, rfl⟩, hm⟩ := h3 (Set.range x) ⟨x 0, 0, rfl⟩
    rcases hm (x (j + 1)) ⟨j + 1, rfl⟩ with h | h
    · exact wo_asymm h2 h (hx j)
    · exact wo_irrefl h2 _ (h ▸ hx j)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    intro A hA
    by_contra hno
    push_neg at hno
    have hg : ∀ x : A, ∃ y : A, r y x := by
      intro x
      obtain ⟨y, hy, hxy⟩ := hno x x.2
      refine ⟨⟨y, hy⟩, ?_⟩
      rcases h2 x y with ⟨a1, _, _⟩ | ⟨_, a2, _⟩ | ⟨_, _, a3⟩
      · exact absurd a1 hxy.1
      · exact absurd a2 hxy.2
      · exact a3
    choose g hg using hg
    obtain ⟨a0, ha0⟩ := hA
    apply h3
    refine ⟨fun j => ((g^[j] ⟨a0, ha0⟩ : A) : S), fun j => ?_⟩
    have := hg (g^[j] ⟨a0, ha0⟩)
    rw [← Function.iterate_succ_apply' g j] at this
    exact this

end f

namespace g

/-- Part (g). -/
theorem solved : statement := by
  rintro S r ⟨h1, h2, h3⟩ P ih x
  by_contra hx
  obtain ⟨m, hm, hmin⟩ := h3 {z | ¬P z} ⟨x, hx⟩
  apply hm
  refine ih m fun y hy => ?_
  by_contra hy'
  rcases hmin y hy' with h | h
  · exact wo_asymm h2 h hy
  · exact wo_irrefl h2 _ (h ▸ hy)

end g

end TAOCP.S1_2_1.Ex15
