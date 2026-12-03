/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_1.Ex27

/-! # Exercise 4.1-27: a solution

The first exponent `e₀` is the exponent of `2` in `n`, since the other terms are divisible by
`2 ^ (e₀ + 1)`; this gives uniqueness. For existence, an even `n` is twice a smaller number, and an
odd `n ≠ 1` is `1 - 2 m` with `m` smaller in the measure `negMeasure`.
-/

namespace TAOCP.S4_1.Ex27

/-- Adding `1` to every exponent doubles the value. -/
theorem reversing_shift : ∀ es : List ℕ, reversing (es.map (· + 1)) = 2 * reversing es
  | [] => by simp [reversing]
  | e :: es => by
    simp only [List.map_cons, reversing, reversing_shift es, pow_succ]
    ring

theorem pairwise_shift {es : List ℕ} (h : es.Pairwise (· < ·)) :
    (es.map (· + 1)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact h.imp fun hab => by omega

/-- Every exponent at least `k` makes the value divisible by `2 ^ k`. -/
theorem pow_dvd_reversing (k : ℕ) : ∀ es : List ℕ, (∀ e ∈ es, k ≤ e) → (2 : ℤ) ^ k ∣ reversing es
  | [], _ => by simp [reversing]
  | e :: es, h => by
    rw [reversing]
    exact dvd_sub (pow_dvd_pow 2 (h e (by simp)))
      (pow_dvd_reversing k es fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- A nonempty increasing list with first exponent `e` has value `2 ^ e` times an odd number. -/
theorem reversing_cons (e : ℕ) (es : List ℕ) (h : (e :: es).Pairwise (· < ·)) :
    ∃ t : ℤ, reversing (e :: es) = 2 ^ e * (1 - 2 * t) := by
  obtain ⟨t, ht⟩ := pow_dvd_reversing (e + 1) es fun x hx => (List.pairwise_cons.1 h).1 x hx
  exact ⟨t, by rw [reversing, ht, pow_succ]; ring⟩

theorem unique : ∀ es₁ es₂ : List ℕ, es₁.Pairwise (· < ·) → es₂.Pairwise (· < ·) →
    reversing es₁ = reversing es₂ → es₁ = es₂
  | [], [], _, _, _ => rfl
  | [], e :: es, _, h₂, h => by
    obtain ⟨t, ht⟩ := reversing_cons e es h₂
    rw [ht, reversing] at h
    rcases mul_eq_zero.1 h.symm with h | h
    · exact absurd h (pow_ne_zero _ two_ne_zero)
    · omega
  | e :: es, [], h₁, _, h => by
    obtain ⟨t, ht⟩ := reversing_cons e es h₁
    rw [ht, reversing] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (pow_ne_zero _ two_ne_zero)
    · omega
  | e₁ :: es₁, e₂ :: es₂, h₁, h₂, h => by
    obtain ⟨t₁, ht₁⟩ := reversing_cons e₁ es₁ h₁
    obtain ⟨t₂, ht₂⟩ := reversing_cons e₂ es₂ h₂
    have he : e₁ = e₂ := by
      have key : ∀ a b : ℕ, ∀ s₁ s₂ : ℤ, a < b →
          (2 : ℤ) ^ a * (1 - 2 * s₁) ≠ 2 ^ b * (1 - 2 * s₂) := by
        intro a b s₁ s₂ hab hc
        obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
        rw [pow_add, pow_succ, mul_assoc, mul_assoc] at hc
        have hc' := mul_left_cancel₀ (pow_ne_zero a two_ne_zero) hc
        generalize (2 : ℤ) ^ d * (1 - 2 * s₂) = X at hc'
        omega
      rcases lt_trichotomy e₁ e₂ with hlt | heq | hgt
      · exact absurd (ht₁.symm.trans (h.trans ht₂)) (key _ _ _ _ hlt)
      · exact heq
      · exact absurd (ht₂.symm.trans (h.symm.trans ht₁)) (key _ _ _ _ hgt)
    subst he
    have ht : reversing es₁ = reversing es₂ := by
      simp only [reversing] at h
      linarith
    rw [unique es₁ es₂ h₁.of_cons h₂.of_cons ht]

theorem exists_rep_aux (k : ℕ) : ∀ n : ℤ, negMeasure n = k → n ≠ 0 →
    ∃ es : List ℕ, es.Pairwise (· < ·) ∧ reversing es = n := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n hμ hn
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · obtain ⟨n', rfl⟩ : ∃ n', n = 2 * n' := ⟨n / 2, by omega⟩
    have hn' : n' ≠ 0 := by omega
    have hlt : negMeasure n' < k := by
      rw [← hμ]
      unfold negMeasure
      split_ifs <;> omega
    obtain ⟨es, hs, hv⟩ := ih _ hlt n' rfl hn'
    exact ⟨es.map (· + 1), pairwise_shift hs, by rw [reversing_shift, hv]⟩
  · by_cases h1 : n = 1
    · exact ⟨[0], by simp, by simp [reversing, h1]⟩
    obtain ⟨m, hm⟩ : ∃ m, 1 - n = 2 * m := ⟨(1 - n) / 2, by omega⟩
    have hm0 : m ≠ 0 := by omega
    have hlt : negMeasure m < k := by
      rw [← hμ]
      unfold negMeasure
      split_ifs <;> omega
    obtain ⟨es, hs, hv⟩ := ih _ hlt m rfl hm0
    refine ⟨0 :: es.map (· + 1), ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, pairwise_shift hs⟩
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      omega
    · rw [reversing, reversing_shift, hv]
      simp only [pow_zero]
      omega

/-- The solution of exercise 4.1-27. -/
theorem solved : statement := by
  intro n hn
  obtain ⟨es, hs, hv⟩ := exists_rep_aux _ n rfl hn
  exact ⟨es, ⟨hs, hv⟩, fun es' ⟨hs', hv'⟩ => unique es' es hs' hs (hv'.trans hv.symm)⟩

end TAOCP.S4_1.Ex27
