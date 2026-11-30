/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Analysis.Complex.Norm
import TAOCP.Notation.Logs

/-!
# Section 1.2.2: Numbers, powers and logarithms

This file states the laws of exponents and of logarithms of Section 1.2.2, and the method of the section for computing a logarithm to base 10 by repeated squaring. All numbers are real, and the base `b` of a power is positive.

* Eq. (2) is the decimal expansion of a real number cut after `k` digits, written with the floor function. Eq. (3) is the absolute value of a complex number.
* Eq. (4) defines the integer powers by recursion. `ipow` is that definition, and `eq4` shows that it is the power of Mathlib.
* Eqs. (5) to (7) are the laws of exponents, the roots and the bracketing of a real power. Mathlib defines the real power `b ^ x` in its own way, so the book's definitions become theorems here.
* Eqs. (9), (11) and (12) are the laws of logarithms: the inverse of the power, the log of a product and the log of a power.
* Eqs. (13) to (15) are `lg`, the change of base and `ln`.
* Eq. (16) is the bracketing of `y ^ (10 ^ k)` between two powers of the base.
* Eqs. (17) to (19) are the binary digits of `log₁₀ x`. `xSeq`, `bBit` and `eSeq` are the sequences of the method.
* `digits_length` and `digits_le_iff` relate the number of decimal digits of a natural number to `log₁₀`. They are not numbered items of the section.
-/
namespace TAOCP.S1_2_2

/-- Eq. (2) of Section 1.2.2: the decimal expansion `n + 0.d₁d₂...` of `x`, cut after `k` digits. The number `n + d₁/10 + ... + d_k/10 ^ k` is `⌊10 ^ k x⌋ / 10 ^ k`, and `x` is at least this number and less than this number plus `1 / 10 ^ k`. -/
theorem eq2 (x : ℝ) (k : ℕ) :
    (⌊(10 : ℝ) ^ k * x⌋ : ℝ) / 10 ^ k ≤ x ∧
      x < (⌊(10 : ℝ) ^ k * x⌋ : ℝ) / 10 ^ k + 1 / 10 ^ k := by
  have hk : (0 : ℝ) < 10 ^ k := by positivity
  have h1 := Int.floor_le ((10 : ℝ) ^ k * x)
  have h2 := Int.lt_floor_add_one ((10 : ℝ) ^ k * x)
  constructor
  · rw [div_le_iff₀ hk]
    linarith
  · rw [← add_div, lt_div_iff₀ hk]
    linarith

/-- Eq. (3) of Section 1.2.2: the absolute value of `z = x + iy` is `√(x ^ 2 + y ^ 2)`. The product of `z` and its conjugate is `x ^ 2 + y ^ 2`, which is `|z| ^ 2`. -/
theorem eq3 (z : ℂ) :
    ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) ∧
      z * (starRingEnd ℂ) z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) ∧ z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  refine ⟨Complex.norm_eq_sqrt_sq_add_sq z, ?_, ?_⟩
  · rw [Complex.mul_conj, Complex.normSq_apply]
    push_cast
    ring
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring

/-- The negative powers of `b`, by the recursion of Eq. (4): `b ^ (-0) = 1` and `b ^ (-(n + 1)) = b ^ (-n) / b`. -/
noncomputable def ipowNeg (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ipowNeg b n / b

/-- The nonnegative powers of `b`, by the recursion of Eq. (4): `b ^ 0 = 1` and `b ^ (n + 1) = b ^ n * b`. -/
def ipowNat (b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ipowNat b n * b

/-- The integer power of Eq. (4), as the book defines it by recursion on the exponent. -/
noncomputable def ipow (b : ℝ) : ℤ → ℝ
  | Int.ofNat n => ipowNat b n
  | Int.negSucc n => ipowNeg b (n + 1)

/-- The nonnegative powers of Eq. (4) agree with the power of Mathlib. -/
theorem ipowNat_eq (b : ℝ) (n : ℕ) : ipowNat b n = b ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ipowNat, ih, pow_succ]

/-- The negative powers of Eq. (4) are the inverses of the nonnegative powers. -/
theorem ipowNeg_eq (b : ℝ) (n : ℕ) : ipowNeg b n = (b ^ n)⁻¹ := by
  induction n with
  | zero => simp [ipowNeg]
  | succ n ih => rw [ipowNeg, ih, pow_succ, mul_inv, div_eq_mul_inv, mul_comm]

/-- Eq. (4) of Section 1.2.2: the recursive definition of the integer powers agrees with the power of Mathlib. -/
theorem eq4 (b : ℝ) (n : ℤ) : ipow b n = b ^ n := by
  cases n with
  | ofNat n => simp only [ipow, ipowNat_eq, Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc n => simp only [ipow, ipowNeg_eq, zpow_negSucc]

/-- Eq. (5) of Section 1.2.2 for integer exponents, as the book first states it: `b ^ (x + y) = b ^ x b ^ y` and `(b ^ x) ^ y = b ^ (x y)` for `b > 0` and integers `x` and `y`. -/
theorem eq5_int {b : ℝ} (hb : 0 < b) (x y : ℤ) :
    b ^ (x + y) = b ^ x * b ^ y ∧ (b ^ x) ^ y = b ^ (x * y) :=
  ⟨zpow_add₀ hb.ne' x y, (zpow_mul b x y).symm⟩

/-- Eq. (5) of Section 1.2.2, first law, for real exponents: `b ^ (x + y) = b ^ x * b ^ y` for `b > 0`. The book states the real case after it defines `b ^ x` for real `x`. -/
theorem eq5_add {b : ℝ} (hb : 0 < b) (x y : ℝ) : b ^ (x + y) = b ^ x * b ^ y :=
  Real.rpow_add hb x y

/-- Eq. (5) of Section 1.2.2, second law, for real exponents: `(b ^ x) ^ y = b ^ (x * y)` for `b > 0`. -/
theorem eq5_mul {b : ℝ} (hb : 0 < b) (x y : ℝ) : (b ^ x) ^ y = b ^ (x * y) :=
  (Real.rpow_mul hb.le x y).symm

/-- The `m`-th root of Section 1.2.2: for `u > 0` and `m ≥ 1` there is exactly one `v > 0` with `v ^ m = u`. -/
theorem root_existsUnique {u : ℝ} (hu : 0 < u) {m : ℕ} (hm : 1 ≤ m) :
    ∃! v : ℝ, 0 < v ∧ v ^ m = u := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h1 : (u ^ ((1 : ℝ) / m)) ^ m = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, one_div_mul_cancel hm0, Real.rpow_one]
  refine ⟨u ^ ((1 : ℝ) / m), ⟨Real.rpow_pos_of_pos hu _, h1⟩, ?_⟩
  rintro v ⟨hv, hvm⟩
  exact (pow_left_inj₀ hv.le (Real.rpow_nonneg hu.le _) (by omega)).mp (hvm.trans h1.symm)

/-- Eq. (6) of Section 1.2.2: for `b > 0` and `q ≥ 1`, the power `b ^ (p / q)` is the `q`-th root of `b ^ p`, written as the power `1 / q` of `b ^ p`. -/
theorem eq6 {b : ℝ} (hb : 0 < b) (p : ℤ) (q : ℕ) (_hq : 1 ≤ q) :
    b ^ ((p : ℝ) / q) = (b ^ p) ^ ((1 : ℝ) / q) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul hb.le, mul_one_div]

/-- Eq. (6) of Section 1.2.2, the defining property of the root: the `q`-th power of `b ^ (p / q)` is `b ^ p`. -/
theorem eq6_pow {b : ℝ} (hb : 0 < b) (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    (b ^ ((p : ℝ) / q)) ^ q = b ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, div_mul_cancel₀ _ (by positivity), Real.rpow_intCast]

/-- Eq. (6) of Section 1.2.2 as the book defines it: `b ^ (p / q)` is the `q`-th root of `b ^ p`, that is, the only positive `v` with `v ^ q = b ^ p`. -/
theorem eq6_root {b : ℝ} (hb : 0 < b) (p : ℤ) (q : ℕ) (hq : 1 ≤ q) {v : ℝ} (hv : 0 < v)
    (hvq : v ^ q = b ^ p) : v = b ^ ((p : ℝ) / q) :=
  (root_existsUnique (zpow_pos hb p) hq).unique ⟨hv, hvq⟩
    ⟨Real.rpow_pos_of_pos hb _, eq6_pow hb p q hq⟩

/-- Eq. (7) of Section 1.2.2 in a general form: for `b > 1`, an exponent between two bounds gives a power between the powers of the bounds. `eq7_digits` takes for the bounds the two sides of Eq. (2), as the book does. -/
theorem eq7 {b : ℝ} (hb : 1 < b) {lo hi x : ℝ} (h1 : lo ≤ x) (h2 : x < hi) :
    b ^ lo ≤ b ^ x ∧ b ^ x < b ^ hi :=
  ⟨Real.rpow_le_rpow_of_exponent_le hb.le h1, Real.rpow_lt_rpow_of_exponent_lt hb h2⟩

/-- Eq. (7) of Section 1.2.2 as the book writes it: for `b > 1`, `b ^ x` lies between the powers of `b` at the two sides of Eq. (2). The book uses this to define `b ^ x`. Here `b ^ x` is the power of Mathlib, and the statement shows that it is the number the book defines. -/
theorem eq7_digits {b : ℝ} (hb : 1 < b) (x : ℝ) (k : ℕ) :
    b ^ ((⌊(10 : ℝ) ^ k * x⌋ : ℝ) / 10 ^ k) ≤ b ^ x ∧
      b ^ x < b ^ ((⌊(10 : ℝ) ^ k * x⌋ : ℝ) / 10 ^ k + 1 / 10 ^ k) :=
  eq7 hb (eq2 x k).1 (eq2 x k).2

/-- The powers with base `b ≤ 1` in Section 1.2.2: for `b > 0`, `b ^ x = (1 / b) ^ (-x)`, which is how the book defines the power when `b < 1`; and `1 ^ x = 1`. -/
theorem rpow_eq_one_div_rpow_neg {b : ℝ} (hb : 0 < b) (x : ℝ) :
    b ^ x = (1 / b) ^ (-x) ∧ (1 : ℝ) ^ x = 1 := by
  refine ⟨?_, Real.one_rpow x⟩
  rw [one_div, Real.inv_rpow hb.le, Real.rpow_neg hb.le, inv_inv]

/-- Eq. (9) of Section 1.2.2, first half: `x = b ^ (log_b x)` for `x > 0`, `b > 0` and `b ≠ 1`. -/
theorem eq9_rpow_logb {b x : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (hx : 0 < x) :
    x = b ^ Real.logb b x :=
  (Real.rpow_logb hb hb1 hx).symm

/-- Eq. (9) of Section 1.2.2, second half: `x = log_b (b ^ x)` for `b > 0` and `b ≠ 1`. -/
theorem eq9_logb_rpow {b : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (x : ℝ) :
    x = Real.logb b (b ^ x) :=
  (Real.logb_rpow hb hb1).symm

/-- Eq. (11) of Section 1.2.2: the log of a product is the sum of the logs, for positive `x` and `y`. It holds for every base `b`, so the statement does not need `b > 0` and `b ≠ 1`. -/
theorem eq11 (b : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.logb b (x * y) = Real.logb b x + Real.logb b y :=
  Real.logb_mul hx.ne' hy.ne'

/-- Eq. (12) of Section 1.2.2: `log_b (c ^ y) = y * log_b c` for `c > 0` and real `y`. It holds for every base `b`. -/
theorem eq12 (b : ℝ) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    Real.logb b (c ^ y) = y * Real.logb b c :=
  Real.logb_rpow_eq_mul_logb_of_pos hc

/-- Eq. (13) of Section 1.2.2: `lg x` is the logarithm to base 2. The notation `lg` is defined in `TAOCP.Notation.Logs`. -/
theorem eq13 (x : ℝ) : lg x = Real.logb 2 x := rfl

/-- Eq. (14) of Section 1.2.2: the change of base. The base `b` and the new base `c` are positive and not 1. -/
theorem eq14 {b c : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (hc : 0 < c) (hc1 : c ≠ 1) (x : ℝ) :
    Real.logb c x = Real.logb b x / Real.logb b c := by
  have h1 : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb hb1
  have h2 : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc hc1
  simp only [Real.logb]
  field_simp

/-- Eq. (15) of Section 1.2.2: `ln x` is the logarithm to base `e`. -/
theorem eq15 (x : ℝ) : Real.log x = Real.logb (Real.exp 1) x := by
  simp [Real.logb]

/-- Eq. (16) of Section 1.2.2: if `b ^ x = y` with `b > 1`, then for each `k` there is an integer `m` with `b ^ m ≤ y ^ (10 ^ k) < b ^ (m + 1)`. The integer is `⌊10 ^ k * x⌋`. -/
theorem eq16 {b x y : ℝ} (hb : 1 < b) (hy : b ^ x = y) (k : ℕ) :
    ∃ m : ℤ, b ^ m ≤ y ^ (10 ^ k) ∧ y ^ (10 ^ k) < b ^ (m + 1) := by
  have hb0 : 0 < b := by linarith
  refine ⟨⌊(10 : ℝ) ^ k * x⌋, ?_, ?_⟩
  · have e : y ^ (10 ^ k) = b ^ ((10 : ℝ) ^ k * x) := by
      rw [← hy, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
      push_cast
      rw [mul_comm]
    rw [e, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le hb.le (Int.floor_le _)
  · have e : y ^ (10 ^ k) = b ^ ((10 : ℝ) ^ k * x) := by
      rw [← hy, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
      push_cast
      rw [mul_comm]
    rw [e, ← Real.rpow_intCast]
    apply Real.rpow_lt_rpow_of_exponent_lt hb
    push_cast
    exact Int.lt_floor_add_one _

/-- The numbers `x_k` of Eq. (18) in Section 1.2.2, starting from `x₀`. The next one is the square, divided by 10 when the square is at least 10. -/
noncomputable def xSeq (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => if xSeq x₀ k ^ 2 < 10 then xSeq x₀ k ^ 2 else xSeq x₀ k ^ 2 / 10

/-- The binary digit of Eq. (18) that is produced from `x_k`. In the book it is called `b_(k+1)`. -/
noncomputable def bBit (x₀ : ℝ) (k : ℕ) : ℕ := if xSeq x₀ k ^ 2 < 10 then 0 else 1

/-- The integer `2 ^ k` times `b₁/2 + ... + b_k/2 ^ k`, which is the exponent of 10 in Eq. (19). It satisfies `e_(k+1) = 2 e_k + b_(k+1)`. -/
noncomputable def eSeq (x₀ : ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * eSeq x₀ k + bBit x₀ k

/-- The sum `b₁/2 + ... + b_k/2 ^ k` of the binary digits that Eq. (17) describes is `e_k / 2 ^ k`. -/
theorem eSeq_div (x₀ : ℝ) (k : ℕ) :
    (eSeq x₀ k : ℝ) / 2 ^ k = ∑ j ∈ Finset.range k, (bBit x₀ j : ℝ) / 2 ^ (j + 1) := by
  induction k with
  | zero => simp [eSeq]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, eSeq]
    push_cast
    field_simp
    ring

/-- Eq. (19) of Section 1.2.2: if `1 ≤ x₀ < 10`, then for every `k` we have `1 ≤ x_k < 10` and `x_k * 10 ^ e_k = x₀ ^ (2 ^ k)`. The book writes the second part as `x_k = x ^ (2 ^ k) / 10 ^ (2 ^ k (n + b₁/2 + ... + b_k/2 ^ k))` with `x₀ = x / 10 ^ n`. -/
theorem eq19 {x₀ : ℝ} (h1 : 1 ≤ x₀) (h2 : x₀ < 10) (k : ℕ) :
    1 ≤ xSeq x₀ k ∧ xSeq x₀ k < 10 ∧ xSeq x₀ k * 10 ^ eSeq x₀ k = x₀ ^ (2 ^ k) := by
  induction k with
  | zero => simpa [xSeq, eSeq] using ⟨h1, h2⟩
  | succ k ih =>
    obtain ⟨a1, a2, a3⟩ := ih
    have sq1 : 1 ≤ xSeq x₀ k ^ 2 := by nlinarith
    have sq2 : xSeq x₀ k ^ 2 < 100 := by nlinarith
    have e2 : x₀ ^ (2 ^ (k + 1)) = (xSeq x₀ k * 10 ^ eSeq x₀ k) ^ 2 := by
      rw [a3, ← pow_mul, pow_succ]
    by_cases hc : xSeq x₀ k ^ 2 < 10
    · have hb : bBit x₀ k = 0 := by simp [bBit, hc]
      have hx : xSeq x₀ (k + 1) = xSeq x₀ k ^ 2 := by simp [xSeq, hc]
      refine ⟨by rw [hx]; exact sq1, by rw [hx]; exact hc, ?_⟩
      rw [hx, eSeq, hb, e2]
      ring
    · have hb : bBit x₀ k = 1 := by simp [bBit, hc]
      have hx : xSeq x₀ (k + 1) = xSeq x₀ k ^ 2 / 10 := by simp [xSeq, hc]
      have hc' : 10 ≤ xSeq x₀ k ^ 2 := not_lt.mp hc
      refine ⟨by rw [hx]; linarith, by rw [hx]; linarith, ?_⟩
      rw [hx, eSeq, hb, e2]
      ring

/-- Eq. (19) of Section 1.2.2 in the book's form: with `x₀ = x / 10 ^ n`, the number `x_k` is `x ^ (2 ^ k) / 10 ^ (2 ^ k (n + b₁/2 + ... + b_k/2 ^ k))`. -/
theorem eq19_book {x : ℝ} (n : ℤ) (h1 : 1 ≤ x / 10 ^ n) (h2 : x / 10 ^ n < 10) (k : ℕ) :
    xSeq (x / 10 ^ n) k = x ^ (2 ^ k) / (10 : ℝ) ^ ((2 : ℝ) ^ k *
      (n + ∑ j ∈ Finset.range k, (bBit (x / 10 ^ n) j : ℝ) / 2 ^ (j + 1))) := by
  set x₀ := x / 10 ^ n with hx₀
  have h3 := (eq19 h1 h2 k).2.2
  rw [← eSeq_div x₀ k]
  have e1 : (2 : ℝ) ^ k * (n + (eSeq x₀ k : ℝ) / 2 ^ k) =
      ((n * ((2 ^ k : ℕ) : ℤ) : ℤ) : ℝ) + ((eSeq x₀ k : ℕ) : ℝ) := by
    push_cast
    field_simp
  have h10 : (0 : ℝ) < 10 ^ n := by positivity
  have ex : x = x₀ * 10 ^ n := by rw [hx₀, div_mul_cancel₀ _ h10.ne']
  rw [e1, Real.rpow_add (by norm_num : (0 : ℝ) < 10), Real.rpow_intCast, Real.rpow_natCast,
    zpow_mul, zpow_natCast, ex, mul_pow, ← h3]
  field_simp

/-- Eq. (17) of Section 1.2.2, with the error bound that Eq. (19) gives. Let `x > 0` and let `n` be an integer with `1 ≤ x / 10 ^ n < 10`. After `k` steps, the number `n + b₁/2 + ... + b_k/2 ^ k` is at most `log₁₀ x` and is within `1 / 2 ^ k` of it. -/
theorem eq17 {x : ℝ} (hx : 0 < x) (n : ℤ) (h1 : 1 ≤ x / 10 ^ n) (h2 : x / 10 ^ n < 10) (k : ℕ) :
    0 ≤ Real.logb 10 x - (n + ∑ j ∈ Finset.range k, (bBit (x / 10 ^ n) j : ℝ) / 2 ^ (j + 1)) ∧
      Real.logb 10 x - (n + ∑ j ∈ Finset.range k, (bBit (x / 10 ^ n) j : ℝ) / 2 ^ (j + 1)) <
        1 / 2 ^ k := by
  set x₀ := x / 10 ^ n with hx₀
  obtain ⟨a1, a2, a3⟩ := eq19 h1 h2 k
  have hx0pos : 0 < x₀ := by linarith
  have hlog : Real.logb 10 x₀ = Real.logb 10 x - n := by
    rw [hx₀, Real.logb_div hx.ne' (by positivity), ← Real.rpow_intCast,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hy : 0 < xSeq x₀ k := by linarith
  have hp : (0 : ℝ) < 10 ^ eSeq x₀ k := by positivity
  have hlo : (eSeq x₀ k : ℝ) ≤ 2 ^ k * Real.logb 10 x₀ := by
    have : Real.logb 10 ((10 : ℝ) ^ eSeq x₀ k) ≤ Real.logb 10 (x₀ ^ (2 ^ k)) := by
      apply Real.logb_le_logb_of_le (by norm_num) hp
      rw [← a3]; nlinarith
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    simpa using this
  have hhi : 2 ^ k * Real.logb 10 x₀ < (eSeq x₀ k : ℝ) + 1 := by
    have : Real.logb 10 (x₀ ^ (2 ^ k)) < Real.logb 10 ((10 : ℝ) ^ (eSeq x₀ k + 1)) := by
      apply Real.logb_lt_logb (by norm_num) (by positivity)
      rw [← a3, pow_succ]; nlinarith
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    simpa using this
  rw [← eSeq_div x₀ k]
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  constructor
  · rw [hlog] at hlo
    have : (eSeq x₀ k : ℝ) / 2 ^ k ≤ Real.logb 10 x - n := by
      rw [div_le_iff₀ hk]; linarith
    linarith
  · rw [hlog] at hhi
    have : Real.logb 10 x - n < ((eSeq x₀ k : ℝ) + 1) / 2 ^ k := by
      rw [lt_div_iff₀ hk]; linarith
    rw [add_div] at this
    have e : 1 / (2 : ℝ) ^ k = 1 / 2 ^ k := rfl
    linarith

/-- A fact used with Section 1.2.2, not a numbered item: the number of decimal digits of a positive integer `n` is `⌊log₁₀ n⌋ + 1`. -/
theorem digits_length {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.digits 10 n).length : ℤ) = ⌊Real.logb 10 n⌋ + 1 := by
  have h := Real.floor_logb_natCast (b := 10) (Nat.cast_nonneg (α := ℝ) n)
  rw [Int.log_natCast] at h
  simp only [Nat.cast_ofNat] at h
  rw [Nat.length_digits 10 n (by norm_num) (by omega), h]
  push_cast
  rfl

/-- A fact used with Section 1.2.2, not a numbered item: a natural number `n` has at most `d` decimal digits exactly when `n < 10 ^ d`. -/
theorem digits_le_iff (n d : ℕ) : (Nat.digits 10 n).length ≤ d ↔ n < 10 ^ d :=
  Nat.digits_length_le_iff (by norm_num) n

end TAOCP.S1_2_2
