/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 3.2.1.2: choice of multiplier

The linear congruential sequence with modulus `m`, multiplier `a`, increment `c` and start `x₀` is `X 0 = x₀` and `X (n + 1) = (a * X n + c) mod m`. Its period is the least `l > 0` such that `X (n + l) = X n` for all large `n`.

The sufficiency half of Theorem A is proved here: if `c` is prime to `m`, if `a ≡ 1` modulo every prime factor of `m`, and if `a ≡ 1` modulo `4` when `4 ∣ m`, then the sequence has period `m` for every start `x₀ < m` (`lcgPeriod_eq_of_conditions`). The proof sums the geometric series `geomS a n = 1 + a + ⋯ + a ^ (n - 1)` and uses the lifting-the-exponent lemmas of Mathlib. The valuation of `geomS a n` at a prime `p` with `a ≡ 1 (mod p)` is the valuation of `n` (`geomS_pow_dvd_iff`).
-/

namespace TAOCP.S3_2_1_2

/-- The linear congruential sequence `X (n + 1) = (a * X n + c) mod m` with `X 0 = x₀`. -/
def lcg (m a c x₀ : ℕ) : ℕ → ℕ
  | 0 => x₀
  | n + 1 => (a * lcg m a c x₀ n + c) % m

/-- The period of the sequence: the least `l > 0` such that `X (n + l) = X n` for all `n` from some index on. It is `0` only when no such `l` exists, and that never happens for `m > 0`. -/
noncomputable def lcgPeriod (m a c x₀ : ℕ) : ℕ :=
  sInf {l : ℕ | 0 < l ∧ ∃ μ, ∀ n, μ ≤ n → lcg m a c x₀ (n + l) = lcg m a c x₀ n}

/-- The conditions (i), (ii), (iii) of Theorem A: `c` is prime to `m`, `a ≡ 1` modulo each prime factor of `m`, and `a ≡ 1` modulo `4` when `4 ∣ m`. They say that `b = a - 1` is a multiple of each prime factor of `m` and of `4` when `4 ∣ m`. -/
def TheoremAConditions (m a c : ℕ) : Prop :=
  Nat.Coprime c m ∧ (∀ p, p.Prime → p ∣ m → a ≡ 1 [MOD p]) ∧ (4 ∣ m → a ≡ 1 [MOD 4])

/-- The statement of Theorem A: for `m > 0` and `x₀ < m`, the period is `m` if and only if the three conditions hold. The direction from the conditions to the period is `lcgPeriod_eq_of_conditions`. -/
def theoremA : Prop :=
  ∀ m a c x₀ : ℕ, 0 < m → x₀ < m → (lcgPeriod m a c x₀ = m ↔ TheoremAConditions m a c)

/-- The geometric sum `1 + a + ⋯ + a ^ (n - 1)`. -/
def geomS (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => a * geomS a n + 1

theorem geomS_one (n : ℕ) : geomS 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [geomS, ih]

theorem geomS_mul (a n : ℕ) : ((a : ℤ) - 1) * (geomS a n : ℤ) = (a : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp [geomS]
  | succ n ih =>
    simp only [geomS]
    push_cast
    rw [pow_succ]
    linear_combination (a : ℤ) * ih

theorem geomS_modEq (a p : ℕ) (h : a ≡ 1 [MOD p]) (n : ℕ) : geomS a n ≡ n [MOD p] := by
  induction n with
  | zero => exact Nat.ModEq.refl _
  | succ n ih =>
    have := (h.mul ih).add_right 1
    simpa [geomS, one_mul] using this

/-- The valuation of the geometric sum. Let `p` be a prime, `a ≡ 1 (mod p)`, and `a ≡ 1 (mod 4)` when `p = 2` and `k ≥ 2`. Then `p ^ k` divides `1 + a + ⋯ + a ^ (n - 1)` if and only if `p ^ k` divides `n`. -/
theorem geomS_pow_dvd_iff (p k a n : ℕ) (hp : p.Prime) (hpa : a ≡ 1 [MOD p])
    (h4 : p = 2 → 2 ≤ k → a ≡ 1 [MOD 4]) : p ^ k ∣ geomS a n ↔ p ^ k ∣ n := by
  rcases k with _ | _ | k
  · simp
  · rw [pow_one, ← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    have h := geomS_modEq a p hpa n
    exact ⟨fun h2 => h.symm.trans h2, fun h2 => h.trans h2⟩
  · have hk : 2 ≤ k + 2 := by omega
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have hb : (p : ℤ) ∣ (a : ℤ) - 1 := by
      have := (Nat.modEq_iff_dvd.1 hpa)
      simpa using dvd_neg.2 this
    by_cases ha : a = 1
    · subst ha; simp [geomS_one]
    have hb0 : (a : ℤ) - 1 ≠ 0 := by
      intro h; apply ha; omega
    have hpa' : ¬ (p : ℤ) ∣ (a : ℤ) := by
      intro h
      have h1 : (p : ℤ) ∣ 1 := by
        have := dvd_sub h hb
        simpa using this
      exact hp.one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h1)))
    have hlte : emultiplicity (p : ℤ) ((a : ℤ) ^ n - 1) =
        emultiplicity (p : ℤ) ((a : ℤ) - 1) + emultiplicity (p : ℤ) (n : ℤ) := by
      rcases hp.eq_two_or_odd' with h2 | hodd
      · subst h2
        have h4' := h4 rfl hk
        have h4z : (4 : ℤ) ∣ (a : ℤ) - 1 := by
          have := (Nat.modEq_iff_dvd.1 h4')
          simpa using dvd_neg.2 this
        have := Int.two_pow_sub_pow' (x := (a : ℤ)) (y := 1) n h4z (by simpa using hpa')
        simpa using this
      · have := Int.emultiplicity_pow_sub_pow hp hodd (x := (a : ℤ)) (y := 1) hb hpa' n
        rw [← Int.natCast_emultiplicity] at this
        simpa using this
    have hmul : emultiplicity (p : ℤ) ((a : ℤ) ^ n - 1) =
        emultiplicity (p : ℤ) ((a : ℤ) - 1) + emultiplicity (p : ℤ) (geomS a n : ℤ) := by
      rw [← geomS_mul, emultiplicity_mul hpZ]
    have hfin : emultiplicity (p : ℤ) ((a : ℤ) - 1) ≠ ⊤ := by
      have : FiniteMultiplicity (p : ℤ) ((a : ℤ) - 1) := by
        rw [Int.finiteMultiplicity_iff]
        exact ⟨by simpa using hp.ne_one, hb0⟩
      exact (emultiplicity_lt_top.2 this).ne
    have hcancel : emultiplicity (p : ℤ) (geomS a n : ℤ) = emultiplicity (p : ℤ) (n : ℤ) := by
      rw [hlte] at hmul
      obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.1 hfin
      rw [← he] at hmul
      exact WithTop.add_left_cancel (WithTop.coe_ne_top) hmul.symm
    have e1 : (p : ℤ) ^ (k + 2) ∣ (geomS a n : ℤ) ↔ p ^ (k + 2) ∣ geomS a n := by
      exact_mod_cast Int.natCast_dvd_natCast (m := p ^ (k + 2)) (n := geomS a n)
    have e2 : (p : ℤ) ^ (k + 2) ∣ (n : ℤ) ↔ p ^ (k + 2) ∣ n := by
      exact_mod_cast Int.natCast_dvd_natCast (m := p ^ (k + 2)) (n := n)
    rw [← e1, ← e2, pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, hcancel]

/-- The geometric sum is divisible by `m` exactly when `n` is, under the conditions of Theorem A on `a` and `m`. -/
theorem geomS_dvd_iff (m a n : ℕ) (h2 : ∀ p, p.Prime → p ∣ m → a ≡ 1 [MOD p])
    (h3 : 4 ∣ m → a ≡ 1 [MOD 4]) : m ∣ geomS a n ↔ m ∣ n := by
  have key : ∀ p k : ℕ, p.Prime → p ^ k ∣ m → (p ^ k ∣ geomS a n ↔ p ^ k ∣ n) := by
    intro p k hp hpk
    rcases k with _ | k
    · simp
    · have hpm : p ∣ m := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk
      refine geomS_pow_dvd_iff p (k + 1) a n hp (h2 p hp hpm) fun hp2 hk => h3 ?_
      subst hp2
      exact (pow_dvd_pow 2 hk).trans hpk
  rw [Nat.dvd_iff_prime_pow_dvd_dvd (geomS a n) m, Nat.dvd_iff_prime_pow_dvd_dvd n m]
  exact ⟨fun H p k hp hpk => (key p k hp hpk).1 (H p k hp hpk),
    fun H p k hp hpk => (key p k hp hpk).2 (H p k hp hpk)⟩

theorem lcg_add (m a c x₀ k n : ℕ) :
    lcg m a c x₀ (k + n) = lcg m a c (lcg m a c x₀ k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, lcg, lcg, ih]

theorem lcg_lt (m a c x₀ : ℕ) (hm : 0 < m) (hx : x₀ < m) (n : ℕ) : lcg m a c x₀ n < m := by
  induction n with
  | zero => exact hx
  | succ n _ => exact Nat.mod_lt _ hm

/-- The closed form modulo `m`: `X n ≡ a ^ n * x₀ + c * (1 + a + ⋯ + a ^ (n - 1))`. -/
theorem lcg_modEq (m a c x₀ n : ℕ) :
    (lcg m a c x₀ n : ℤ) ≡ (a : ℤ) ^ n * x₀ + c * geomS a n [ZMOD m] := by
  induction n with
  | zero => simp [lcg, geomS]
  | succ n ih =>
    have h1 : (lcg m a c x₀ (n + 1) : ℤ) ≡ a * (lcg m a c x₀ n : ℤ) + c [ZMOD m] := by
      simp only [lcg]
      push_cast
      exact Int.mod_modEq _ _
    refine h1.trans (((ih.mul_left (a : ℤ)).add_right (c : ℤ)).trans ?_)
    simp only [geomS]
    push_cast
    rw [pow_succ]
    exact congrArg (· % (m : ℤ)) (by ring)

/-- The sequence returns to its start at step `n` exactly when `m` divides `(1 + ⋯ + a ^ (n - 1)) * (b * x₀ + c)`, where `b = a - 1`. -/
theorem lcg_eq_start_iff (m a c x₀ n : ℕ) (hm : 0 < m) (hx : x₀ < m) :
    lcg m a c x₀ n = x₀ ↔
      (m : ℤ) ∣ (geomS a n : ℤ) * (((a : ℤ) - 1) * x₀ + c) := by
  have hlt := lcg_lt m a c x₀ hm hx n
  have hcl := lcg_modEq m a c x₀ n
  have step1 : lcg m a c x₀ n = x₀ ↔ (lcg m a c x₀ n : ℤ) ≡ x₀ [ZMOD m] := by
    rw [Int.natCast_modEq_iff, Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hx]
  have hd : (m : ℤ) ∣ ((a : ℤ) ^ n * x₀ + c * geomS a n) - lcg m a c x₀ n :=
    Int.modEq_iff_dvd.1 hcl
  have e3 : (x₀ : ℤ) - ((a : ℤ) ^ n * x₀ + c * geomS a n) =
      -((geomS a n : ℤ) * (((a : ℤ) - 1) * x₀ + c)) := by
    linear_combination (x₀ : ℤ) * geomS_mul a n
  rw [step1, Int.modEq_iff_dvd,
    ← dvd_neg (b := (geomS a n : ℤ) * (((a : ℤ) - 1) * x₀ + c)), ← e3]
  constructor
  · intro h
    have e : (x₀ : ℤ) - ((a : ℤ) ^ n * x₀ + c * geomS a n) =
        ((x₀ : ℤ) - lcg m a c x₀ n) - (((a : ℤ) ^ n * x₀ + c * geomS a n) - lcg m a c x₀ n) := by
      ring
    rw [e]
    exact dvd_sub h hd
  · intro h
    have e : (x₀ : ℤ) - lcg m a c x₀ n =
        ((x₀ : ℤ) - ((a : ℤ) ^ n * x₀ + c * geomS a n)) +
          (((a : ℤ) ^ n * x₀ + c * geomS a n) - lcg m a c x₀ n) := by
      ring
    rw [e]
    exact dvd_add h hd

/-- Under the conditions of Theorem A the sequence is back at its start at step `n` exactly when `m ∣ n`. -/
theorem lcg_eq_start_iff_dvd (m a c x₀ n : ℕ) (hm : 0 < m) (hx : x₀ < m)
    (h : TheoremAConditions m a c) : lcg m a c x₀ n = x₀ ↔ m ∣ n := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [lcg_eq_start_iff m a c x₀ n hm hx, ← geomS_dvd_iff m a n h2 h3]
  have hcop : IsCoprime (m : ℤ) (((a : ℤ) - 1) * x₀ + c) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime m ((((a : ℤ) - 1) * x₀ + c).natAbs) := by
      refine Nat.coprime_of_dvd fun p hp hpm hpu => ?_
      have hpuz : (p : ℤ) ∣ ((a : ℤ) - 1) * x₀ + c := Int.natCast_dvd.2 hpu
      have hb : (p : ℤ) ∣ (a : ℤ) - 1 := by
        have := Nat.modEq_iff_dvd.1 (h2 p hp hpm)
        simpa using dvd_neg.2 this
      have hc : (p : ℤ) ∣ (c : ℤ) := by
        have := dvd_sub hpuz (dvd_mul_of_dvd_left hb (x₀ : ℤ))
        simpa using this
      have hpc : p ∣ c := Int.natCast_dvd_natCast.1 hc
      exact hp.one_lt.ne' (Nat.dvd_one.1 (h1.gcd_eq_one ▸ Nat.dvd_gcd hpc hpm))
    simpa [Int.gcd] using this
  rw [← Int.natCast_dvd_natCast]
  exact ⟨fun h => IsCoprime.dvd_of_dvd_mul_right hcop h,
    fun h => dvd_mul_of_dvd_left h _⟩

/-- The sufficiency half of Theorem A: under the three conditions the period is `m`, for every start `x₀ < m`. -/
theorem lcgPeriod_eq_of_conditions (m a c x₀ : ℕ) (hm : 0 < m) (hx : x₀ < m)
    (h : TheoremAConditions m a c) : lcgPeriod m a c x₀ = m := by
  have key := fun n => lcg_eq_start_iff_dvd m a c x₀ n hm hx h
  have hmem : m ∈ {l : ℕ | 0 < l ∧ ∃ μ, ∀ n, μ ≤ n →
      lcg m a c x₀ (n + l) = lcg m a c x₀ n} := by
    refine ⟨hm, 0, fun n _ => ?_⟩
    rw [Nat.add_comm n m, lcg_add, (key m).2 dvd_rfl]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨m, hmem⟩ ?_)
  rintro l ⟨hl, μ, hμ⟩
  have h1 := hμ (μ * m) (Nat.le_mul_of_pos_right μ hm)
  have h2 : lcg m a c x₀ (μ * m) = x₀ := (key _).2 (Dvd.intro_left _ rfl)
  rw [lcg_add, h2] at h1
  exact Nat.le_of_dvd hl ((key l).1 h1)

end TAOCP.S3_2_1_2
