/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S3_2_1_2

/-!
# Section 3.2.1.3: potency

The potency of the multiplier `a` modulo `m` is the least `s` with `m ∣ (a - 1) ^ s` (`potency`). It is read for `a ≥ 1`, so that `a - 1` does not truncate.

Proved here:

* Existence and the bound. If every prime factor of `m` divides `b = a - 1`, then `m ∣ b ^ s` for `s` equal to the largest exponent of a prime in `m` (`dvd_pow_maxExp`), so the potency exists and is at most that exponent (`potency_le_maxExp`).
* The exact value `max ⌈e_p / v_p(b)⌉` over the primes `p` of `m` (`potency_eq_sup`), where `e_p` is the exponent of `p` in `m` and `v_p(b)` is the exponent of `p` in `b`.
* `potency_eq_iff`, the characterization used for the computed examples: the potency is `s` when `m ∣ b ^ s` and `m ∤ b ^ t` for `t < s`.
* The expansion (5): starting from `X 0 = 0`, `geomS (b + 1) n = ∑ C(n, j + 1) b ^ j` (`geomS_eq_sum`), and the sequence is congruent modulo `m` to `c * ∑_{j < s} C(n, j + 1) b ^ j` when `m ∣ b ^ s` (`lcg_zero_modEq_sum`, `lcg_zero_eq_sum_mod`).
* The inverse of the multiplier: `(1 + b) * ∑_{j < s} (-b) ^ j ≡ 1` (`inverse_modEq`).
* The potency of `2 ^ k + 1` modulo `2 ^ e` is `⌈e / k⌉` (`potency_two_pow`) and the cases of the text for `m = 2 ^ 35`.

Left out: exercises 6 and 8, which need Table 1 of Section 3.2.1.1 and a statistical argument.
-/

namespace TAOCP.S3_2_1_3

open TAOCP.S3_2_1_2 (lcg geomS geomS_mul geomS_one lcg_modEq lcg_lt TheoremAConditions lcgPeriod
  lcgPeriod_eq_of_conditions)

/-- The potency of the multiplier `a` modulo `m`: the least `s` with `m ∣ (a - 1) ^ s`. The subtraction `a - 1` is meant for `a ≥ 1`. -/
noncomputable def potency (m a : ℕ) : ℕ :=
  sInf {s : ℕ | m ∣ (a - 1) ^ s}

/-- The largest exponent of a prime in the factorization of `m`. -/
def maxExp (m : ℕ) : ℕ := m.primeFactors.sup m.factorization

theorem potency_succ (m b : ℕ) : potency m (b + 1) = sInf {s : ℕ | m ∣ b ^ s} := by
  simp [potency]

/-- Divisibility of a power in terms of exponents of primes: for `m, b ≠ 0`, `m ∣ b ^ s` iff `e_p ≤ s * v_p(b)` for every prime `p`. -/
theorem dvd_pow_iff_factorization (m b s : ℕ) (hm : m ≠ 0) (hb : b ≠ 0) :
    m ∣ b ^ s ↔ ∀ p, p.Prime → m.factorization p ≤ s * b.factorization p := by
  rw [← Nat.factorization_prime_le_iff_dvd hm (pow_ne_zero s hb), Nat.factorization_pow]
  simp

/-- If each prime factor of `m` divides `b`, then `m` divides `b` to the power of the largest exponent in `m`. -/
theorem dvd_pow_maxExp (m b : ℕ) (hm : m ≠ 0) (h : ∀ p, p.Prime → p ∣ m → p ∣ b) :
    m ∣ b ^ maxExp m := by
  by_cases hb : b = 0
  · subst hb
    by_cases hm1 : m = 1
    · subst hm1; simp
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      have h1 : 1 ≤ maxExp m := by
        have : m.factorization p ≤ maxExp m :=
          Finset.le_sup (f := m.factorization) (Nat.mem_primeFactors.2 ⟨hp, hpm, hm⟩)
        have h2 : 0 < m.factorization p := hp.factorization_pos_of_dvd hm hpm
        omega
      rw [zero_pow (by omega)]
      exact dvd_zero _
  · rw [dvd_pow_iff_factorization m b _ hm hb]
    intro p hp
    by_cases hpm : p ∣ m
    · have h1 : m.factorization p ≤ maxExp m :=
        Finset.le_sup (f := m.factorization) (Nat.mem_primeFactors.2 ⟨hp, hpm, hm⟩)
      have h2 : 0 < b.factorization p := hp.factorization_pos_of_dvd hb (h p hp hpm)
      calc m.factorization p ≤ maxExp m := h1
        _ ≤ maxExp m * b.factorization p := Nat.le_mul_of_pos_right _ h2
    · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
      exact Nat.zero_le _

/-- The potency exists: `m ∣ b ^ potency`. -/
theorem dvd_pow_potency (m b : ℕ) (hm : m ≠ 0) (h : ∀ p, p.Prime → p ∣ m → p ∣ b) :
    m ∣ b ^ potency m (b + 1) := by
  rw [potency_succ]
  exact Nat.sInf_mem (s := {s : ℕ | m ∣ b ^ s}) ⟨maxExp m, dvd_pow_maxExp m b hm h⟩

/-- The potency is at most the largest exponent of a prime in `m`. -/
theorem potency_le_maxExp (m b : ℕ) (hm : m ≠ 0) (h : ∀ p, p.Prime → p ∣ m → p ∣ b) :
    potency m (b + 1) ≤ maxExp m := by
  rw [potency_succ]
  exact Nat.sInf_le (dvd_pow_maxExp m b hm h)

/-- Characterization of the potency: it is `s` when `m ∣ (a - 1) ^ s` and no smaller power works. -/
theorem potency_eq_iff (m a s : ℕ) (h : m ∣ (a - 1) ^ s) (hmin : ∀ t < s, ¬ m ∣ (a - 1) ^ t) :
    potency m a = s := by
  unfold potency
  apply le_antisymm (Nat.sInf_le h)
  by_contra hlt
  push Not at hlt
  exact hmin _ hlt (Nat.sInf_mem (s := {s : ℕ | m ∣ (a - 1) ^ s}) ⟨s, h⟩)

/-- For `a = 1` and `m > 1` the potency is `1`. -/
theorem potency_one (m : ℕ) (hm : 1 < m) : potency m 1 = 1 := by
  apply potency_eq_iff
  · simp
  · intro t ht
    have : t = 0 := by omega
    subst this
    simpa using Nat.not_dvd_of_pos_of_lt one_pos hm

/-- The exact value of the potency (exercise 5): for `b ≠ 0` divisible by every prime factor of `m`, the potency of `b + 1` is the maximum over the primes `p` of `m` of `⌈e_p / v_p(b)⌉`. -/
theorem potency_eq_sup (m b : ℕ) (hm : m ≠ 0) (hb : b ≠ 0)
    (h : ∀ p, p.Prime → p ∣ m → p ∣ b) :
    potency m (b + 1) =
      m.primeFactors.sup (fun p => ⌈(m.factorization p : ℚ) / (b.factorization p : ℚ)⌉₊) := by
  set T := m.primeFactors.sup (fun p => ⌈(m.factorization p : ℚ) / (b.factorization p : ℚ)⌉₊)
    with hT
  have key : ∀ s, m ∣ b ^ s ↔ T ≤ s := by
    intro s
    rw [dvd_pow_iff_factorization m b s hm hb, hT, Finset.sup_le_iff]
    constructor
    · intro H p hp
      have hpp := (Nat.mem_primeFactors.1 hp)
      have h2 : 0 < b.factorization p := hpp.1.factorization_pos_of_dvd hb (h p hpp.1 hpp.2.1)
      rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast h2)]
      exact_mod_cast H p hpp.1
    · intro H p hp
      by_cases hpm : p ∣ m
      · have h2 : 0 < b.factorization p := hp.factorization_pos_of_dvd hb (h p hp hpm)
        have := H p (Nat.mem_primeFactors.2 ⟨hp, hpm, hm⟩)
        rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast h2)] at this
        exact_mod_cast this
      · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
        exact Nat.zero_le _
  rw [potency_succ]
  apply le_antisymm
  · exact Nat.sInf_le ((key T).2 le_rfl)
  · exact (key _).1 (Nat.sInf_mem (s := {s : ℕ | m ∣ b ^ s}) ⟨T, (key T).2 le_rfl⟩)

/-- The geometric sum in binomial form: `1 + a + ⋯ + a ^ (n - 1)` for `a = b + 1` equals `∑_{j < n} C(n, j + 1) b ^ j`. -/
theorem geomS_eq_sum (b n : ℕ) :
    geomS (b + 1) n = ∑ j ∈ Finset.range n, n.choose (j + 1) * b ^ j := by
  have hrel : ∀ n, b * geomS (b + 1) n + 1 = (b + 1) ^ n := by
    intro n
    have h := geomS_mul (b + 1) n
    push_cast at h
    have : (b : ℤ) * (geomS (b + 1) n : ℤ) + 1 = ((b : ℤ) + 1) ^ n := by linarith
    exact_mod_cast this
  induction n with
  | zero => simp [geomS]
  | succ n ih =>
    have e1 : ∑ j ∈ Finset.range (n + 1), (n + 1).choose (j + 1) * b ^ j =
        ∑ j ∈ Finset.range (n + 1), n.choose j * b ^ j +
          ∑ j ∈ Finset.range (n + 1), n.choose (j + 1) * b ^ j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, add_mul]
    have e2 : ∑ j ∈ Finset.range (n + 1), n.choose j * b ^ j = (b + 1) ^ n := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_comm]
    have e3 : ∑ j ∈ Finset.range (n + 1), n.choose (j + 1) * b ^ j =
        ∑ j ∈ Finset.range n, n.choose (j + 1) * b ^ j := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero]
    rw [e1, e2, e3, ← ih]
    have := hrel n
    simp only [geomS]
    nlinarith [this]

/-- Terms of `∑_{j < n} C(n, j + 1) b ^ j` from index `s` on are multiples of `b ^ s`, so modulo `m ∣ b ^ s` the sum may be cut off after `s` terms. -/
theorem sum_cutoff (m b s n : ℕ) (hs : m ∣ b ^ s) :
    ∑ j ∈ Finset.range n, n.choose (j + 1) * b ^ j ≡
      ∑ j ∈ Finset.range s, n.choose (j + 1) * b ^ j [MOD m] := by
  rcases le_total s n with h | h
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    have : m ∣ ∑ j ∈ Finset.Ico s n, n.choose (j + 1) * b ^ j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hj' := (Finset.mem_Ico.1 hj).1
      exact Dvd.dvd.mul_left (hs.trans (pow_dvd_pow b hj')) _
    obtain ⟨k, hk⟩ := this
    rw [hk]
    simp [Nat.ModEq]
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    have : ∑ j ∈ Finset.Ico n s, n.choose (j + 1) * b ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have := (Finset.mem_Ico.1 hj).1
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    rw [this, add_zero]

/-- Equation (5): the sequence from `X 0 = 0` with multiplier `b + 1` is congruent modulo `m` to `c * ∑_{j < s} C(n, j + 1) b ^ j` when `m ∣ b ^ s`. -/
theorem lcg_zero_modEq_sum (m b c s n : ℕ) (hs : m ∣ b ^ s) :
    lcg m (b + 1) c 0 n ≡ c * ∑ j ∈ Finset.range s, n.choose (j + 1) * b ^ j [MOD m] := by
  have h := lcg_modEq m (b + 1) c 0 n
  have h2 : lcg m (b + 1) c 0 n ≡ c * geomS (b + 1) n [MOD m] := by
    rw [← Int.natCast_modEq_iff]
    simpa using h
  refine h2.trans ?_
  rw [geomS_eq_sum]
  exact (sum_cutoff m b s n hs).mul_left c

/-- With `m > 0` the value itself is the residue: `X n = (c * ∑_{j < s} C(n, j + 1) b ^ j) mod m`. -/
theorem lcg_zero_eq_sum_mod (m b c s n : ℕ) (hm : 0 < m) (hs : m ∣ b ^ s) :
    lcg m (b + 1) c 0 n = (c * ∑ j ∈ Finset.range s, n.choose (j + 1) * b ^ j) % m := by
  have h := lcg_zero_modEq_sum m b c s n hs
  have hl := lcg_lt m (b + 1) c 0 hm hm n
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt hl] at h
  exact h

/-- The inverse of the multiplier (exercise 7): if `m ∣ b ^ s` then `(1 + b) * ∑_{j < s} (-b) ^ j ≡ 1` modulo `m`. -/
theorem inverse_modEq (m b s : ℕ) (hs : m ∣ b ^ s) :
    ((b : ℤ) + 1) * ∑ j ∈ Finset.range s, (-(b : ℤ)) ^ j ≡ 1 [ZMOD m] := by
  have h := geom_sum_mul_neg (-(b : ℤ)) s
  have e : ((b : ℤ) + 1) * ∑ j ∈ Finset.range s, (-(b : ℤ)) ^ j = 1 - (-(b : ℤ)) ^ s := by
    linear_combination h
  rw [e]
  have hd : (m : ℤ) ∣ (-(b : ℤ)) ^ s := by
    rw [neg_pow]
    exact Dvd.dvd.mul_left (by exact_mod_cast hs) _
  rw [Int.modEq_iff_dvd]
  have : (1 : ℤ) - (1 - (-(b : ℤ)) ^ s) = (-(b : ℤ)) ^ s := by ring
  rw [this]
  exact hd

/-- The potency of `2 ^ k + 1` modulo `2 ^ e` is `⌈e / k⌉`, written `(e + k - 1) / k` for `k ≥ 1`. The subtraction `e + k - 1` does not truncate since `k ≥ 1`. -/
theorem potency_two_pow (e k : ℕ) (hk : 0 < k) : potency (2 ^ e) (2 ^ k + 1) = (e + k - 1) / k := by
  have hdvd : ∀ s, 2 ^ e ∣ (2 ^ k + 1 - 1) ^ s ↔ e ≤ k * s := by
    intro s
    rw [Nat.add_sub_cancel, ← pow_mul, Nat.pow_dvd_pow_iff_le_right (by norm_num)]
  have h1 := Nat.div_add_mod (e + k - 1) k
  have h2 : (e + k - 1) % k < k := Nat.mod_lt _ hk
  apply potency_eq_iff
  · rw [hdvd]
    generalize k * ((e + k - 1) / k) = z at h1
    omega
  · intro t ht
    rw [hdvd]
    have h3 : k * (t + 1) ≤ k * ((e + k - 1) / k) := Nat.mul_le_mul_left _ ht
    rw [Nat.mul_add, mul_one] at h3
    generalize k * ((e + k - 1) / k) = z at h1 h3
    generalize k * t = y at h3
    omega

/-- For `m = 2 ^ 35` and `a = 2 ^ k + 1`, the potency is `2` for `18 ≤ k ≤ 34`. -/
theorem potency_two_pow_35_eq_two (k : ℕ) (h1 : 18 ≤ k) (h2 : k ≤ 34) :
    potency (2 ^ 35) (2 ^ k + 1) = 2 := by
  rw [potency_two_pow _ _ (by omega)]
  interval_cases k <;> rfl

/-- For `m = 2 ^ 35` and `a = 2 ^ k + 1`, the potency is `3` for `12 ≤ k ≤ 17`. -/
theorem potency_two_pow_35_eq_three (k : ℕ) (h1 : 12 ≤ k) (h2 : k ≤ 17) :
    potency (2 ^ 35) (2 ^ k + 1) = 3 := by
  rw [potency_two_pow _ _ (by omega)]
  interval_cases k <;> rfl

/-- For `m = 2 ^ 35` and `a = 2 ^ k + 1`, the potency is `4` for `9 ≤ k ≤ 11`. -/
theorem potency_two_pow_35_eq_four (k : ℕ) (h1 : 9 ≤ k) (h2 : k ≤ 11) :
    potency (2 ^ 35) (2 ^ k + 1) = 4 := by
  rw [potency_two_pow _ _ (by omega)]
  interval_cases k <;> rfl

end TAOCP.S3_2_1_3
