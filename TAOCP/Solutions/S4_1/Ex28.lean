/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_1.Ex28

/-! # Exercise 4.1-28: a solution

Write `β = 1 + i`. If the exponents are `e₀ < e₁ < ...`, the value is `β ^ e₀ (1 + i β t)` for a
Gaussian integer `t`, and `β` does not divide `1 + i β t`; so `e₀` is the exponent of `β` in the
number, which gives uniqueness. For existence, a multiple `β w` of `β` is handled through `w`, and
any other `z` is `1 + i β u` with `u` of smaller norm, except for the five numbers `i`, `-i`,
`-1`, `-2 + i` and `-2 - i`, whose representations are given explicitly.
-/

namespace TAOCP.S4_1.Ex28

/-- Adding `1` to every exponent multiplies the value by `1 + i`. -/
theorem revolving_shift : ∀ es : List ℕ,
    revolving (es.map (· + 1)) = ⟨1, 1⟩ * revolving es
  | [] => by simp [revolving]
  | e :: es => by
    simp only [List.map_cons, revolving, revolving_shift es, pow_succ]
    ring

theorem pairwise_shift {es : List ℕ} (h : es.Pairwise (· < ·)) :
    (es.map (· + 1)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact h.imp fun hab => by omega

theorem beta_ne_zero : (⟨1, 1⟩ : GaussianInt) ≠ 0 := by
  simp [Zsqrtd.ext_iff]

/-- Every exponent at least `k` makes the value divisible by `(1 + i) ^ k`. -/
theorem pow_dvd_revolving (k : ℕ) : ∀ es : List ℕ, (∀ e ∈ es, k ≤ e) →
    (⟨1, 1⟩ : GaussianInt) ^ k ∣ revolving es
  | [], _ => by simp [revolving]
  | e :: es, h => by
    rw [revolving]
    exact dvd_add (pow_dvd_pow _ (h e (by simp)))
      (dvd_mul_of_dvd_right
        (pow_dvd_revolving k es fun x hx => h x (List.mem_cons_of_mem _ hx)) _)

/-- `1 + i` does not divide `1 + i (1 + i) t`. -/
theorem not_dvd (t : GaussianInt) : ¬ (⟨1, 1⟩ : GaussianInt) ∣ 1 + ⟨0, 1⟩ * ⟨1, 1⟩ * t := by
  rintro ⟨w, hw⟩
  have h1 : (1 : GaussianInt) = ⟨1, 1⟩ * (w - ⟨0, 1⟩ * t) := by
    rw [mul_sub, ← hw]
    ring
  generalize w - ⟨0, 1⟩ * t = v at h1
  obtain ⟨x, y⟩ := v
  rw [Zsqrtd.ext_iff] at h1
  simp at h1
  omega

/-- A nonempty increasing list with first exponent `e` has value `(1 + i) ^ e (1 + i (1 + i) t)`. -/
theorem revolving_cons (e : ℕ) (es : List ℕ) (h : (e :: es).Pairwise (· < ·)) :
    ∃ t : GaussianInt, revolving (e :: es) = ⟨1, 1⟩ ^ e * (1 + ⟨0, 1⟩ * ⟨1, 1⟩ * t) := by
  obtain ⟨t, ht⟩ := pow_dvd_revolving (e + 1) es fun x hx => (List.pairwise_cons.1 h).1 x hx
  exact ⟨t, by rw [revolving, ht, pow_succ]; ring⟩

theorem revolving_ne_zero (e : ℕ) (es : List ℕ) (h : (e :: es).Pairwise (· < ·)) :
    revolving (e :: es) ≠ 0 := by
  obtain ⟨t, ht⟩ := revolving_cons e es h
  rw [ht]
  intro h0
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact pow_ne_zero _ beta_ne_zero h0
  · exact not_dvd t (by rw [h0]; exact dvd_zero _)

theorem unique : ∀ es₁ es₂ : List ℕ, es₁.Pairwise (· < ·) → es₂.Pairwise (· < ·) →
    revolving es₁ = revolving es₂ → es₁ = es₂
  | [], [], _, _, _ => rfl
  | [], e :: es, _, h₂, h => absurd h.symm (revolving_ne_zero e es h₂)
  | e :: es, [], h₁, _, h => absurd h (revolving_ne_zero e es h₁)
  | e₁ :: es₁, e₂ :: es₂, h₁, h₂, h => by
    obtain ⟨t₁, ht₁⟩ := revolving_cons e₁ es₁ h₁
    obtain ⟨t₂, ht₂⟩ := revolving_cons e₂ es₂ h₂
    have he : e₁ = e₂ := by
      have key : ∀ a b : ℕ, ∀ s₁ s₂ : GaussianInt, a < b →
          (⟨1, 1⟩ : GaussianInt) ^ a * (1 + ⟨0, 1⟩ * ⟨1, 1⟩ * s₁) ≠
            ⟨1, 1⟩ ^ b * (1 + ⟨0, 1⟩ * ⟨1, 1⟩ * s₂) := by
        intro a b s₁ s₂ hab hc
        obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
        have hc' : (1 : GaussianInt) + ⟨0, 1⟩ * ⟨1, 1⟩ * s₁ =
            (⟨1, 1⟩ : GaussianInt) * (⟨1, 1⟩ ^ d * (1 + ⟨0, 1⟩ * ⟨1, 1⟩ * s₂)) :=
          mul_left_cancel₀ (pow_ne_zero a beta_ne_zero) (hc.trans (by ring))
        exact not_dvd s₁ ⟨_, hc'⟩
      rcases lt_trichotomy e₁ e₂ with hlt | heq | hgt
      · exact absurd (ht₁.symm.trans (h.trans ht₂)) (key _ _ _ _ hlt)
      · exact heq
      · exact absurd (ht₂.symm.trans (h.symm.trans ht₁)) (key _ _ _ _ hgt)
    subst he
    have ht : revolving es₁ = revolving es₂ := by
      simp only [revolving] at h
      exact mul_left_cancel₀ (by simp [Zsqrtd.ext_iff] : (⟨0, 1⟩ : GaussianInt) ≠ 0)
        (add_left_cancel h)
    rw [unique es₁ es₂ h₁.of_cons h₂.of_cons ht]

theorem exists_rep_aux (k : ℕ) : ∀ z : GaussianInt, (z.re ^ 2 + z.im ^ 2).toNat = k → z ≠ 0 →
    ∃ es : List ℕ, es.Pairwise (· < ·) ∧ revolving es = z := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rintro ⟨a, b⟩ hμ hz
  simp only at hμ
  have hz' : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hz
    rw [hc.1, hc.2]
    rfl
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hz' with h | h
    · nlinarith [mul_self_pos.2 h, sq_nonneg b]
    · nlinarith [mul_self_pos.2 h, sq_nonneg a]
  rcases Int.emod_two_eq_zero_or_one (a + b) with hpar | hpar
  · -- `1 + i` divides `a + b i`
    obtain ⟨p, hp⟩ : ∃ p, a + b = 2 * p := ⟨(a + b) / 2, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, b - a = 2 * q := ⟨(b - a) / 2, by omega⟩
    have hw : (⟨a, b⟩ : GaussianInt) = ⟨1, 1⟩ * ⟨p, q⟩ := by
      rw [Zsqrtd.ext_iff]
      simp
      omega
    have hw0 : (⟨p, q⟩ : GaussianInt) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hw
      exact hz hw
    have h4 : 4 * (p ^ 2 + q ^ 2) = 2 * (a ^ 2 + b ^ 2) := by
      linear_combination (-(a + b + 2 * p)) * hp + (-(b - a + 2 * q)) * hq
    have hlt : (p ^ 2 + q ^ 2).toNat < k := by
      rw [← hμ]
      exact (Int.toNat_lt_toNat hpos).2 (by nlinarith)
    obtain ⟨es, hs, hv⟩ := ih _ hlt ⟨p, q⟩ rfl hw0
    exact ⟨es.map (· + 1), pairwise_shift hs, by rw [revolving_shift, hv, hw]⟩
  · by_cases hex : (a + 1) ^ 2 + b ^ 2 ≤ 2
    · have ha : -2 ≤ a ∧ a ≤ 0 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
      have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + 1)]
      obtain ⟨ha1, ha2⟩ := ha
      obtain ⟨hb1, hb2⟩ := hb
      interval_cases a <;> interval_cases b <;> simp at hpar hex
      · exact ⟨[0, 1, 3, 4, 5], by decide, by norm_num [revolving, Zsqrtd.ext_iff, pow_succ]⟩
      · exact ⟨[0, 1, 2, 3, 4], by decide, by norm_num [revolving, Zsqrtd.ext_iff, pow_succ]⟩
      · exact ⟨[0, 2], by decide, by norm_num [revolving, Zsqrtd.ext_iff, pow_succ]⟩
      · exact ⟨[0, 1, 2], by decide, by norm_num [revolving, Zsqrtd.ext_iff, pow_succ]⟩
      · exact ⟨[0, 1], by decide, by norm_num [revolving, Zsqrtd.ext_iff, pow_succ]⟩
    · push_neg at hex
      obtain ⟨p, hp⟩ : ∃ p, b - a + 1 = 2 * p := ⟨(b - a + 1) / 2, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, 1 - a - b = 2 * q := ⟨(1 - a - b) / 2, by omega⟩
      have hw : (⟨a, b⟩ : GaussianInt) = 1 + ⟨0, 1⟩ * (⟨1, 1⟩ * ⟨p, q⟩) := by
        rw [Zsqrtd.ext_iff]
        simp
        omega
      by_cases hu : (⟨p, q⟩ : GaussianInt) = 0
      · refine ⟨[0], by simp, ?_⟩
        rw [hw, hu]
        simp [revolving]
      have h4 : 4 * (p ^ 2 + q ^ 2) = 2 * ((a - 1) ^ 2 + b ^ 2) := by
        linear_combination (-(b - a + 1 + 2 * p)) * hp + (-(1 - a - b + 2 * q)) * hq
      have hlt : (p ^ 2 + q ^ 2).toNat < k := by
        rw [← hμ]
        exact (Int.toNat_lt_toNat hpos).2 (by nlinarith)
      obtain ⟨es, hs, hv⟩ := ih _ hlt ⟨p, q⟩ rfl hu
      refine ⟨0 :: es.map (· + 1), ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, pairwise_shift hs⟩
        obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
        omega
      · rw [revolving, revolving_shift, hv, hw, pow_zero]

/-- The solution of exercise 4.1-28. -/
theorem solved : statement := by
  intro z hz
  obtain ⟨es, hs, hv⟩ := exists_rep_aux _ z rfl hz
  exact ⟨es, ⟨hs, hv⟩, fun es' ⟨hs', hv'⟩ => unique es' es hs' hs (hv'.trans hv.symm)⟩

end TAOCP.S4_1.Ex28
