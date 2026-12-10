/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Problems.S4_3_2.Ex13

namespace TAOCP.S4_3_2.Ex13

theorem add_mod_eq_iff {A B N : ℕ} (h : B < N) : (A + B) % N = B ↔ N ∣ A := by
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro e
    have : A + B ≡ 0 + B [MOD N] := by
      show (A + B) % N = (0 + B) % N
      rw [e, zero_add, Nat.mod_eq_of_lt h]
    exact Nat.ModEq.add_right_cancel' B this
  · intro e
    have := Nat.ModEq.add_right B e
    rw [zero_add] at this
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt h]

theorem helper_pp {p n a b : ℕ} (hp : p.Prime) (hab : Nat.Coprime a b) :
    p ^ n ∣ a * b ↔ p ^ n ∣ a ∨ p ^ n ∣ b := by
  constructor
  · intro h
    by_cases ha : p ∣ a
    · have hb : ¬ p ∣ b := by
        intro hb
        have := Nat.dvd_gcd ha hb
        rw [hab.gcd_eq_one] at this
        exact hp.not_dvd_one this
      left
      exact (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).2 hb)).dvd_of_dvd_mul_right h
    · right
      exact (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).2 ha)).dvd_of_dvd_mul_left h
  · rintro (h | h)
    · exact Dvd.dvd.mul_right h b
    · exact Dvd.dvd.mul_left h a

theorem part_a : ∀ n x : ℕ, 1 < x → x < 10 ^ n →
    (x ^ 2 % 10 ^ n = x ↔ (x % 5 ^ n = 0 ∧ x % 2 ^ n = 1) ∨ (x % 5 ^ n = 1 ∧ x % 2 ^ n = 0)) := by
  intro n x h1 h2
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have hn : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at h2
    omega
  have h2n : 1 < 2 ^ n := Nat.one_lt_pow hn (by norm_num)
  have h5n : 1 < 5 ^ n := Nat.one_lt_pow hn (by norm_num)
  have hcop : Nat.Coprime (y + 1) y := Nat.isCoprime_iff_coprime.1 ⟨1, -1, by push_cast; ring⟩
  have h25 : Nat.Coprime (2 ^ n) (5 ^ n) := Nat.Coprime.pow n n (by norm_num)
  have h10 : (10 : ℕ) ^ n = 2 ^ n * 5 ^ n := by rw [← mul_pow]; norm_num
  rw [h10] at h2 ⊢
  have m2 : (y + 1) % 2 ^ n = 1 ↔ 2 ^ n ∣ y := add_mod_eq_iff h2n
  have m5 : (y + 1) % 5 ^ n = 1 ↔ 5 ^ n ∣ y := add_mod_eq_iff h5n
  have z2 : (y + 1) % 2 ^ n = 0 ↔ 2 ^ n ∣ y + 1 := ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩
  have z5 : (y + 1) % 5 ^ n = 0 ↔ 5 ^ n ∣ y + 1 := ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩
  rw [show (y + 1) ^ 2 = (y + 1) * y + (y + 1) by ring, add_mod_eq_iff h2, m2, m5, z2, z5]
  have nx : ¬ (2 ^ n ∣ y + 1 ∧ 5 ^ n ∣ y + 1) := by
    rintro ⟨a, b⟩
    have := Nat.le_of_dvd (by omega) (h25.mul_dvd_of_dvd_of_dvd a b)
    linarith
  have ny : ¬ (2 ^ n ∣ y ∧ 5 ^ n ∣ y) := by
    rintro ⟨a, b⟩
    have := Nat.le_of_dvd (by omega) (h25.mul_dvd_of_dvd_of_dvd a b)
    linarith
  constructor
  · intro h
    have ha := (helper_pp Nat.prime_two hcop).1 (dvd_trans (dvd_mul_right (2 ^ n) (5 ^ n)) h)
    have hb := (helper_pp Nat.prime_five hcop).1 (dvd_trans (dvd_mul_left (5 ^ n) (2 ^ n)) h)
    tauto
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact h25.mul_dvd_of_dvd_of_dvd (Dvd.dvd.mul_left b (y + 1)) (Dvd.dvd.mul_right a y)
    · exact h25.mul_dvd_of_dvd_of_dvd (Dvd.dvd.mul_right b y) (Dvd.dvd.mul_left a (y + 1))

/-- Part (b) over the integers, for any modulus `N`. -/
theorem lift_int {N x y : ℤ} (hN : 0 < N) (hx1 : 1 < x) (hx2 : x < N) (hx3 : x ^ 2 % N = x)
    (hy : y = (3 * x ^ 2 - 2 * x ^ 3) % N ^ 2) :
    1 < y ∧ y < N ^ 2 ∧ y ^ 2 % N ^ 2 = y := by
  have hN2 : 0 < N ^ 2 := by positivity
  obtain ⟨k, hk⟩ : ∃ k, x ^ 2 - x = N * k := ⟨x ^ 2 / N, by
    have := Int.mul_ediv_add_emod (x ^ 2) N
    linarith⟩
  have hy0 : 0 ≤ y := hy ▸ Int.emod_nonneg _ hN2.ne'
  have hyN : y < N ^ 2 := hy ▸ Int.emod_lt_of_pos _ hN2
  obtain ⟨q, hq⟩ : ∃ q, 3 * x ^ 2 - 2 * x ^ 3 = y + N ^ 2 * q :=
    ⟨(3 * x ^ 2 - 2 * x ^ 3) / N ^ 2, by
      have := Int.mul_ediv_add_emod (3 * x ^ 2 - 2 * x ^ 3) (N ^ 2)
      rw [hy]
      linarith⟩
  refine ⟨?_, hyN, ?_⟩
  · have e : y = x + N * (-(2 * x - 1) * k - N * q) := by
      linear_combination (-(2 * x - 1)) * hk - hq
    have hmod : y % N = x := by
      rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) hx2]
    have h1 := Int.mul_ediv_add_emod y N
    have h2 := mul_nonneg hN.le (Int.ediv_nonneg hy0 hN.le)
    linarith
  · have e : y ^ 2 = y + N ^ 2 * (k ^ 2 * ((2 * x - 1) ^ 2 - 4)
        - 2 * (3 * x ^ 2 - 2 * x ^ 3) * q + N ^ 2 * q ^ 2 + q) := by
      linear_combination (((2 * x - 1) ^ 2 - 4) * (x ^ 2 - x + N * k)) * hk
        - (y + (3 * x ^ 2 - 2 * x ^ 3) - N ^ 2 * q - 1) * hq
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hy0 hyN]

theorem part_b : ∀ n x : ℕ, 1 < x → x < 10 ^ n → x ^ 2 % 10 ^ n = x →
    ∀ y : ℤ, y = (3 * (x : ℤ) ^ 2 - 2 * (x : ℤ) ^ 3) % 10 ^ (2 * n) →
      1 < y ∧ y < 10 ^ (2 * n) ∧ y ^ 2 % 10 ^ (2 * n) = y := by
  intro n x h1 h2 h3 y hy
  have hNN : (10 : ℤ) ^ (2 * n) = ((10 : ℤ) ^ n) ^ 2 := by ring
  rw [hNN] at hy ⊢
  exact lift_int (by positivity) (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by exact_mod_cast h3) hy

theorem part_c : ∀ c x y : ℤ, c * x ≡ 1 [ZMOD y] →
    (3 * c ^ 2 - 2 * c ^ 3 * x) * x ^ 2 ≡ 1 [ZMOD y ^ 2] := by
  intro c x y h
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h
  refine Int.modEq_iff_dvd.2 ⟨k ^ 2 * (3 - 2 * y * k), ?_⟩
  linear_combination (3 * (c * x + (1 - y * k))
    - 2 * ((c * x) ^ 2 + c * x * (1 - y * k) + (1 - y * k) ^ 2)) * hk

/-- The two-digit automorph `25` lifts to the four-digit automorph `0625`, which has a leading
zero. -/
theorem lift_25 : (3 * 25 ^ 2 - 2 * 25 ^ 3 : ℤ) % 10 ^ 4 = 625 := by norm_num

theorem solved : statement := ⟨part_a, part_b, part_c⟩

end TAOCP.S4_3_2.Ex13
