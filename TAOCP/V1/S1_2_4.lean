/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Section 1.2.4: integer functions and elementary number theory

This file states the floor and ceiling facts of the section, the `mod` operation for real arguments (`kmod` of `TAOCP.Notation`), the numbered equations (1) to (8), the Laws A to D of congruences, and Theorem F (Fermat). It also states the law of inverses and the unique factorization of integers into primes.

The congruence of the book, `x ≡ y (modulo z)`, is `Congr x y z`, which says `kmod x z = kmod y z` for real arguments. For integers it is `Int.ModEq`, and `congr_intCast` is the bridge. Two integers are relatively prime when `Int.gcd` of them is 1.
-/

namespace TAOCP.S1_2_4

open TAOCP

/-! ### Floor and ceiling -/

/-- The floor of `√2` is 1. -/
theorem floor_sqrt_two : ⌊Real.sqrt 2⌋ = 1 := by
  rw [Int.floor_eq_iff]
  constructor
  · push_cast; apply Real.le_sqrt_of_sq_le; norm_num
  · push_cast; rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The ceiling of `√2` is 2. -/
theorem ceil_sqrt_two : ⌈Real.sqrt 2⌉ = 2 := by
  rw [Int.ceil_eq_iff]
  constructor
  · push_cast; rw [Real.lt_sqrt (by norm_num)]; norm_num
  · push_cast; apply Real.sqrt_le_iff.2; constructor <;> norm_num

/-- The floor of `1/2` is 0. -/
theorem floor_half : ⌊(1 / 2 : ℝ)⌋ = 0 := by
  rw [Int.floor_eq_iff]; norm_num

/-- The ceiling of `-1/2` is 0. -/
theorem ceil_neg_half : ⌈(-1 / 2 : ℝ)⌉ = 0 := by
  rw [Int.ceil_eq_iff]; norm_num

/-- The floor of `-1/2` is `-1`, not 0. -/
theorem floor_neg_half : ⌊(-1 / 2 : ℝ)⌋ = -1 := by
  rw [Int.floor_eq_iff]; norm_num

/-- The ceiling equals the floor exactly when `x` is an integer. -/
theorem ceil_eq_floor_iff (x : ℝ) : ⌈x⌉ = ⌊x⌋ ↔ ∃ n : ℤ, x = n := by
  constructor
  · intro h
    refine ⟨⌊x⌋, le_antisymm ?_ (Int.floor_le x)⟩
    calc x ≤ ⌈x⌉ := Int.le_ceil x
      _ = ⌊x⌋ := by exact_mod_cast h
  · rintro ⟨n, rfl⟩
    simp

/-- The ceiling is one more than the floor exactly when `x` is not an integer. -/
theorem ceil_eq_floor_add_one_iff (x : ℝ) : ⌈x⌉ = ⌊x⌋ + 1 ↔ ¬ ∃ n : ℤ, x = n := by
  rw [← ceil_eq_floor_iff]
  have h1 := Int.floor_le_ceil x
  have h2 := Int.ceil_le_floor_add_one x
  omega

/-- The floor of `-x` is minus the ceiling of `x`. -/
theorem floor_neg (x : ℝ) : ⌊-x⌋ = -⌈x⌉ := Int.floor_neg

/-- The chain `x - 1 < ⌊x⌋ ≤ x ≤ ⌈x⌉ < x + 1`. -/
theorem floor_ceil_chain (x : ℝ) :
    x - 1 < ⌊x⌋ ∧ (⌊x⌋ : ℝ) ≤ x ∧ x ≤ ⌈x⌉ ∧ (⌈x⌉ : ℝ) < x + 1 :=
  ⟨Int.sub_one_lt_floor x, Int.floor_le x, Int.le_ceil x, Int.ceil_lt_add_one x⟩

/-! ### The mod operation -/

/-- Eq. (1) of Section 1.2.4, first case: `x mod y = x - y ⌊x/y⌋` when `y ≠ 0`. -/
theorem eq1_ne (x y : ℝ) (_ : y ≠ 0) : kmod x y = x - y * ⌊x / y⌋ := rfl

/-- Eq. (1) of Section 1.2.4, second case: `x mod 0 = x`. -/
theorem eq1_zero (x : ℝ) : kmod x 0 = x := kmod_zero x

/-- Eq. (2) of Section 1.2.4: for `y ≠ 0`, `0 ≤ x/y - ⌊x/y⌋ = (x mod y)/y < 1`. -/
theorem eq2 (x y : ℝ) (hy : y ≠ 0) :
    0 ≤ x / y - ⌊x / y⌋ ∧ x / y - ⌊x / y⌋ = kmod x y / y ∧ kmod x y / y < 1 := by
  have h : kmod x y / y = x / y - ⌊x / y⌋ := by
    unfold kmod; field_simp
  rw [h]
  exact ⟨sub_nonneg.2 (Int.floor_le _), rfl, by linarith [Int.lt_floor_add_one (x / y)]⟩

/-- Consequence (a) of Eq. (2): for `y > 0`, `0 ≤ x mod y < y`. -/
theorem eq2a (x y : ℝ) (hy : 0 < y) : 0 ≤ kmod x y ∧ kmod x y < y := by
  obtain ⟨h1, h2, h3⟩ := eq2 x y hy.ne'
  rw [← h2] at h3
  have h4 : kmod x y / y = x / y - ⌊x / y⌋ := h2.symm
  constructor
  · have : 0 ≤ kmod x y / y := by rw [h4]; exact h1
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hy))
  · have := (div_lt_one hy).1 (by rw [h4]; linarith)
    exact this

/-- Consequence (b) of Eq. (2): for `y < 0`, `0 ≥ x mod y > y`. -/
theorem eq2b (x y : ℝ) (hy : y < 0) : kmod x y ≤ 0 ∧ y < kmod x y := by
  obtain ⟨h1, h2, h3⟩ := eq2 x y hy.ne
  constructor
  · have : 0 ≤ kmod x y / y := by rw [← h2]; exact h1
    by_contra h
    push_neg at h
    have := div_neg_of_pos_of_neg h hy
    linarith
  · have := (div_lt_one_of_neg hy).1 h3
    exact this

/-- Consequence (c) of Eq. (2): `x - x mod y` is an integer multiple of `y`. -/
theorem eq2c (x y : ℝ) : ∃ k : ℤ, x - kmod x y = k * y :=
  ⟨⌊x / y⌋, by unfold kmod; ring⟩

/-- Eq. (3) of Section 1.2.4: `5 mod 3 = 2`. -/
theorem eq3_a : kmod (5 : ℝ) 3 = 2 := by
  unfold kmod
  have : ⌊(5 : ℝ) / 3⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
  rw [this]; norm_num

/-- Eq. (3) of Section 1.2.4: `18 mod 3 = 0`. -/
theorem eq3_b : kmod (18 : ℝ) 3 = 0 := by
  unfold kmod
  have : ⌊(18 : ℝ) / 3⌋ = 6 := by rw [Int.floor_eq_iff]; norm_num
  rw [this]; norm_num

/-- Eq. (3) of Section 1.2.4: `-2 mod 3 = 1`. -/
theorem eq3_c : kmod (-2 : ℝ) 3 = 1 := by
  unfold kmod
  have : ⌊(-2 : ℝ) / 3⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num
  rw [this]; norm_num

/-- For `y ≠ 0`, `x mod y = 0` exactly when `x` is a multiple of `y`. -/
theorem kmod_eq_zero_iff (x y : ℝ) (hy : y ≠ 0) : kmod x y = 0 ↔ ∃ k : ℤ, x = k * y := by
  constructor
  · intro h
    exact ⟨⌊x / y⌋, by unfold kmod at h; linarith⟩
  · rintro ⟨k, rfl⟩
    unfold kmod
    rw [mul_div_assoc, div_self hy, mul_one, Int.floor_intCast]
    ring

/-- The book's `y ∣ x` for a positive integer `y` and an integer `x` is `x mod y = 0`. -/
theorem dvd_iff_kmod_eq_zero (y : ℕ) (hy : 0 < y) (x : ℤ) :
    (y : ℤ) ∣ x ↔ kmod (x : ℝ) (y : ℝ) = 0 := by
  rw [kmod_eq_zero_iff _ _ (by exact_mod_cast hy.ne')]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : (x : ℝ) = ((y * k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- The display before Eq. (4) of Section 1.2.4: the tangent only depends on `x mod π`, since it has period `π`. -/
theorem tan_kmod_pi (x : ℝ) : Real.tan x = Real.tan (kmod x Real.pi) := by
  unfold kmod
  rw [mul_comm Real.pi]
  exact (Real.tan_periodic.sub_int_mul_eq _).symm

/-- Eq. (4) of Section 1.2.4: `x = ⌊x⌋ + (x mod 1)`. -/
theorem eq4 (x : ℝ) : x = ⌊x⌋ + kmod x 1 := by
  unfold kmod; simp

/-! ### Congruence -/

/-- The congruence `x ≡ y (modulo z)` of Eq. (5): `x mod z = y mod z`. -/
def Congr (x y z : ℝ) : Prop := kmod x z = kmod y z

/-- Eq. (5) of Section 1.2.4: `x ≡ y (modulo z)` means that `x - y` is an integer multiple of `z`. -/
theorem eq5 (x y z : ℝ) : Congr x y z ↔ ∃ k : ℤ, x - y = k * z := by
  by_cases hz : z = 0
  · subst hz
    simp [Congr, sub_eq_zero]
  · constructor
    · intro h
      refine ⟨⌊x / z⌋ - ⌊y / z⌋, ?_⟩
      unfold Congr kmod at h
      push_cast; linarith
    · rintro ⟨k, hk⟩
      have hx : x / z = y / z + k := by
        field_simp; linarith
      unfold Congr kmod
      rw [hx, Int.floor_add_intCast]
      push_cast
      have : x = y + k * z := by linarith
      rw [this]; ring_nf

/-- For integers the congruence of the book is `Int.ModEq`. -/
theorem congr_intCast (a b m : ℤ) : Congr (a : ℝ) (b : ℝ) (m : ℝ) ↔ a ≡ b [ZMOD m] := by
  rw [eq5, Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have : ((b - a : ℤ) : ℝ) = ((m * -k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have : ((b - a : ℤ) : ℝ) = ((m * k : ℤ) : ℝ) := by rw [hk]
    push_cast at this ⊢
    linarith

/-! ### Laws of congruences -/

/-- Law A of Section 1.2.4: congruences modulo `m` can be added, subtracted and multiplied. -/
theorem lawA (m a b x y : ℤ) (h1 : a ≡ b [ZMOD m]) (h2 : x ≡ y [ZMOD m]) :
    a + x ≡ b + y [ZMOD m] ∧ a - x ≡ b - y [ZMOD m] ∧ a * x ≡ b * y [ZMOD m] :=
  ⟨h1.add h2, h1.sub h2, h1.mul h2⟩

/-- Law B of Section 1.2.4: a factor that is coprime to the modulus can be cancelled. From `a x ≡ b y` and `a ≡ b` modulo `m`, with `gcd(a, m) = 1`, we get `x ≡ y` modulo `m`. -/
theorem lawB (m a b x y : ℤ) (hg : Int.gcd a m = 1) (h1 : a * x ≡ b * y [ZMOD m])
    (h2 : a ≡ b [ZMOD m]) : x ≡ y [ZMOD m] := by
  have hc : IsCoprime m a := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hg
  have h3 : a * x ≡ a * y [ZMOD m] := h1.trans (h2.symm.mul_right y)
  have : m ∣ a * (y - x) := by
    have := Int.modEq_iff_dvd.1 h3
    rw [mul_sub]; exact this
  exact Int.modEq_iff_dvd.2 (hc.dvd_of_dvd_mul_left this)

/-- Law C of Section 1.2.4: for `n ≠ 0`, `a ≡ b` modulo `m` if and only if `a n ≡ b n` modulo `m n`. -/
theorem lawC (m n a b : ℤ) (hn : n ≠ 0) : a ≡ b [ZMOD m] ↔ a * n ≡ b * n [ZMOD m * n] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, ← sub_mul]
  exact (mul_dvd_mul_iff_right hn).symm

/-- Law D of Section 1.2.4: for relatively prime `r` and `s`, `a ≡ b` modulo `r s` if and only if `a ≡ b` modulo `r` and modulo `s`. -/
theorem lawD (r s a b : ℤ) (h : Int.gcd r s = 1) :
    a ≡ b [ZMOD r * s] ↔ a ≡ b [ZMOD r] ∧ a ≡ b [ZMOD s] :=
  (Int.modEq_and_modEq_iff_modEq_mul h).symm

/-- The law of inverses (exercise 1.2.4-19): if `n` and `m` are relatively prime, some `n'` has `n n' ≡ 1` modulo `m`. -/
theorem law_of_inverses (n m : ℤ) (h : Int.gcd n m = 1) : ∃ n' : ℤ, n * n' ≡ 1 [ZMOD m] := by
  refine ⟨Int.gcdA n m, ?_⟩
  have := Int.gcd_eq_gcd_ab n m
  rw [h] at this
  apply Int.modEq_iff_dvd.2
  exact ⟨Int.gcdB n m, by push_cast at this; linarith⟩

/-! ### Primes and Theorem F -/

/-- A prime is an integer greater than 1 whose only positive divisors are 1 and itself. -/
theorem prime_def (p : ℕ) : p.Prime ↔ 1 < p ∧ ∀ d : ℕ, d ∣ p → d = 1 ∨ d = p :=
  Nat.prime_def

/-- Theorem F of Section 1.2.4 (Fermat): `a ^ p ≡ a` modulo `p` for a prime `p` and any integer `a`. -/
theorem theoremF (p : ℕ) (hp : p.Prime) (a : ℤ) : a ^ p ≡ a [ZMOD p] := by
  haveI := Fact.mk hp
  have h : ((a : ZMod p)) ^ p = a := ZMod.pow_card _
  exact (ZMod.intCast_eq_intCast_iff _ _ p).1 (by push_cast; exact h)

/-- Eq. (6) of Section 1.2.4: the `p` numbers `k a mod p` for `0 ≤ k < p` are distinct when `p` is prime and does not divide `a`. Here `%` is `Int.emod`, which agrees with the book's `mod` because `p > 0`. -/
theorem eq6 (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    Set.InjOn (fun k : ℕ => (k * a) % (p : ℤ)) (Set.Iio p) := by
  intro x hx y hy hxy
  simp only [Set.mem_Iio] at hx hy
  have hc : Int.gcd a p = 1 := by
    have : IsCoprime (p : ℤ) a := (Nat.prime_iff_prime_int.1 hp |>.coprime_iff_not_dvd).2 ha
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm] at this
    exact this
  have h1 : (x : ℤ) * a ≡ (y : ℤ) * a [ZMOD p] := hxy
  have h2 : (x : ℤ) ≡ y [ZMOD p] :=
    lawB p a a x y hc (by simpa [mul_comm] using h1) Int.ModEq.rfl
  have h3 := Int.emod_emod_of_dvd (x : ℤ) (dvd_refl (p : ℤ))
  have : (x : ℤ) % p = (y : ℤ) % p := h2
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hx),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hy)] at this
  exact_mod_cast this

/-- Eq. (7) of Section 1.2.4: `a (2a) ... ((p-1)a) ≡ 1 · 2 ... (p-1)` modulo `p`, for `a` not divisible by `p`. -/
theorem eq7 (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    (∏ k ∈ Finset.Ico 1 p, ((k : ℤ) * a)) ≡ ∏ k ∈ Finset.Ico 1 p, (k : ℤ) [ZMOD p] := by
  haveI := Fact.mk hp
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  have hne : (a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have : ∏ k ∈ Finset.Ico 1 p, ((k : ZMod p) * a) =
      (a : ZMod p) ^ (p - 1) * ∏ k ∈ Finset.Ico 1 p, (k : ZMod p) := by
    rw [Finset.prod_mul_distrib]
    simp [mul_comm]
  rw [this, ZMod.pow_card_sub_one_eq_one hne, one_mul]

/-- Eq. (8) of Section 1.2.4: `a^p (1 · 2 ... (p-1)) ≡ a (1 · 2 ... (p-1))` modulo `p`. -/
theorem eq8 (p : ℕ) (hp : p.Prime) (a : ℤ) :
    a ^ p * (∏ k ∈ Finset.Ico 1 p, (k : ℤ)) ≡ a * ∏ k ∈ Finset.Ico 1 p, (k : ℤ) [ZMOD p] :=
  (theoremF p hp a).mul_right _

/-! ### Unique factorization -/

/-- The fundamental theorem of arithmetic (exercise 1.2.4-21): every integer `n > 1` is a product of primes in nondecreasing order, in exactly one way. -/
theorem fundamental_theorem (n : ℕ) (hn : 1 < n) :
    ∃! l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.Pairwise (· ≤ ·) ∧ l.prod = n := by
  refine ⟨n.primeFactorsList, ⟨fun p hp => Nat.prime_of_mem_primeFactorsList hp, ?_,
    Nat.prod_primeFactorsList (by omega)⟩, ?_⟩
  · exact List.sortedLE_iff_pairwise.1 (Nat.primeFactorsList_sorted n)
  · rintro l ⟨hp, hs, hprod⟩
    have hperm : l.Perm n.primeFactorsList :=
      Nat.primeFactorsList_unique hprod (fun p hp' => hp p hp')
    exact List.Perm.eq_of_pairwise (fun a _ b _ h1 h2 => le_antisymm h1 h2) hs
      (List.sortedLE_iff_pairwise.1 (Nat.primeFactorsList_sorted n)) hperm

end TAOCP.S1_2_4
