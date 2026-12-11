/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_2

/-!
# Section 4.2.3: double-precision calculations

The model is the one of `TAOCP/V2/S4_2_1.lean` and `TAOCP/V2/S4_2_2.lean`: numbers live in an
ordered field with a floor, `expo b x` is the exponent of `x` in base `b`, and `IsFP b p x` says
that `x` has at most `p` significant digits. A double-precision number is a pair `(u_m, u_l)` of
single-precision parts with the value `u_m + u_l`; the low part is stored already scaled, so the
book's `u_m + ε u_l` is `u_m + u_l` here. The routines of the section do not round: they
truncate toward zero, digit positions that fall off a register are lost, and the final
normalization keeps the leading `P` digits.

The file defines:

* `truncMult b k x`, the truncation of `x` toward zero to a multiple of `b ^ k`, and
  `truncTo b p x`, the truncation to `p` significant digits (the "rounding omitted" of the
  normalization routine);
* `Double`, the pairs `(u_m, u_l)` with their value, and `split b n x`, the split of a number into
  its leading `n` digits and the rest;
* `fastTwoSum`, the pair `(u ⊕ v, (u ⊖ (u ⊕ v)) ⊕ v)` of Theorem 4.2.2C;
* `daddCore` and `dadd`, Program A: with `|u| ≥ |v|`, the operand `v` is aligned with `u` and the
  digits beyond the accumulator are lost, then the exact sum is normalized and truncated; the
  parameter `g` is the number of extra accumulator digits (`g = 0` for Program A, `g = 1` for the
  nine-byte accumulator of exercise 5);
* `dmulSum` and `dmul`, Program M: the three partial products `u_m v_m`, `u_m v_l`, `u_l v_m` of
  Fig. 4 are cut at the vertical line, `u_l v_l` is dropped, and the sum is normalized and
  truncated; `g = 1` moves the vertical line one place to the right (exercise 4);
* `ddivText`, the division method that follows Eq. (2), on fractions.

It proves:

* the properties of truncation: it gives a `p`-digit number at most the argument in absolute value,
  within one unit of the last place, monotone on nonnegative numbers, odd, and the identity on
  `p`-digit numbers;
* the exact splits behind the routines: a `2n`-digit number is the sum of two `n`-digit halves
  (`split_val`, `isFP_split_hi`, `isFP_split_lo`), the product of a `p`-digit and a `q`-digit
  number has `p + q` digits (`isFP_mul`), so that the product of two words splits exactly into a
  high and a low word (`mul_split`), the rounding error of a product of two `p`-digit numbers is
  a `p`-digit number (`isFP_mul_sub_roundTo`, the basis of 2Product), and `fastTwoSum` keeps the
  exact sum for `b ≤ 3` with a low part of at most half a unit in the last place of the sum;
* for Program A: its relative error is at most `b - 1` (`dadd_rel_err`, exercise 7); with one
  more accumulator digit it is less than `b ^ (1 - P)` (`dadd_rel_err_guard`, exercise 8);
* for Program M with `P + 2 = 2 n` digits (eight bytes in two five-byte words): the result is at
  most the exact product, its least significant digit is at most two units below the exact
  product truncated to `P` digits (`dmul_trunc_sub_le`, the remark after Program M), its relative
  error is less than `3 b ^ (1 - P)` (`dmul_rel_err`, exercise 7), and less than
  `(b + 2) b ^ (-P)` with the vertical line moved (`dmul_rel_err_guard`, exercise 8); a stale
  digit below the vertical line does not change the result (`dmul_garbage`, exercise 2);
* decimal examples checked by `decide +kernel`: the worst case `1 - 0.99999999` of Program A, a
  product that Program M gets two units low, and the gain of the improved routines on them.

Program M and the error bounds are stated for positive operands: the programs work with
magnitudes and attach the sign at the end, and `dmul_neg_left`, `dmul_neg_right` show that the
model does the same. Exponent overflow and underflow are not modelled (exponents are
unbounded), and the MIX listings themselves, with their timing, are left out. Program D is
modelled only through the hand method of exercise 1.
-/

namespace TAOCP.S4_2_3

open TAOCP.S4_2_1 TAOCP.S4_2_2

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

variable {b : ℕ}

/-! ### Powers of the base and exponents -/

theorem zpow_add_base (hb : 1 < b) (i j : ℤ) : (b : K) ^ (i + j) = (b : K) ^ i * (b : K) ^ j :=
  zpow_add₀ (base_pos hb).ne' i j

omit [IsStrictOrderedRing K] in
theorem expo_neg (x : K) : expo b (-x) = expo b x := by simp [expo]

/-- The exponent is monotone in the absolute value. -/
theorem expo_le_expo (hb : 1 < b) {x y : K} (hx : x ≠ 0) (h : |x| ≤ |y|) :
    expo b x ≤ expo b y := by
  have hy : y ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at h
    exact hx (abs_nonpos_iff.1 h)
  have h1 := (expo_spec hb hx).1
  have h2 := (expo_spec hb hy).2
  have := lt_of_zpow_base_lt hb (h1.trans_lt (h.trans_lt h2))
  omega

theorem lt_zpow_of_expo_le (hb : 1 < b) {x : K} {k : ℤ} (hx : x ≠ 0) (h : expo b x ≤ k) :
    |x| < (b : K) ^ k :=
  (expo_spec hb hx).2.trans_le (zpow_base_mono hb h)

theorem Mult.mul (hb : 1 < b) {k l : ℤ} {x y : K} (hx : Mult b k x) (hy : Mult b l y) :
    Mult b (k + l) (x * y) := by
  obtain ⟨M, rfl⟩ := hx
  obtain ⟨N, rfl⟩ := hy
  exact ⟨M * N, by rw [zpow_add_base hb]; push_cast; ring⟩

/-- A multiple of `b ^ k` that is positive is at least `b ^ k`. -/
theorem Mult.le_of_pos (hb : 1 < b) {k : ℤ} {x : K} (hx : Mult b k x) (h : 0 < x) :
    (b : K) ^ k ≤ x := by
  by_contra hc
  push Not at hc
  have := hx.eq_zero hb (by rw [abs_of_pos h]; exact hc)
  linarith

/-- If `c < a + b ^ k` for two multiples of `b ^ k`, then `c ≤ a`; the form with a gap. -/
theorem Mult.le_sub_of_lt (hb : 1 < b) {k : ℤ} {a c : K} (ha : Mult b k a) (hc : Mult b k c)
    (h : c < a) : c ≤ a - (b : K) ^ k :=
  Mult.le_of_lt_add hb (ha.sub ⟨1, by simp⟩) hc (by linarith)

/-! ### Truncation toward zero -/

/-- `x` truncated toward zero to a multiple of `b ^ k`: the digits of weight below `b ^ k` are
lost, as when a register is shifted right. -/
def truncMult (b : ℕ) (k : ℤ) (x : K) : K :=
  if 0 ≤ x then (⌊x / (b : K) ^ k⌋ : K) * (b : K) ^ k
  else -((⌊-x / (b : K) ^ k⌋ : K) * (b : K) ^ k)

omit [IsStrictOrderedRing K] in
theorem truncMult_of_nonneg {k : ℤ} {x : K} (hx : 0 ≤ x) :
    truncMult b k x = (⌊x / (b : K) ^ k⌋ : K) * (b : K) ^ k := ite_eq_left hx

omit [IsStrictOrderedRing K] in
@[simp] theorem truncMult_zero (k : ℤ) : truncMult b k (0 : K) = 0 := by simp [truncMult]

theorem truncMult_neg (k : ℤ) (x : K) : truncMult b k (-x) = -truncMult b k x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [truncMult, ite_eq_left (by linarith), truncMult, ite_eq_right (by linarith), neg_neg]
  · rw [h, neg_zero, truncMult_zero, neg_zero]
  · rw [truncMult, ite_eq_right (by linarith), truncMult, ite_eq_left h.le, neg_neg]

omit [IsStrictOrderedRing K] in
theorem truncMult_mult (k : ℤ) (x : K) : Mult b k (truncMult b k x) := by
  unfold truncMult
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨-⌊-x / (b : K) ^ k⌋, by push_cast; ring⟩

theorem truncMult_nonneg (hb : 1 < b) {k : ℤ} {x : K} (hx : 0 ≤ x) : 0 ≤ truncMult b k x := by
  rw [truncMult_of_nonneg hx]
  have hs := zpow_base_pos (K := K) hb k
  have : (0 : K) ≤ (⌊x / (b : K) ^ k⌋ : K) := by
    exact_mod_cast Int.floor_nonneg.2 (div_nonneg hx hs.le)
  positivity

theorem truncMult_le (hb : 1 < b) {k : ℤ} {x : K} (hx : 0 ≤ x) : truncMult b k x ≤ x := by
  rw [truncMult_of_nonneg hx]
  have hs := zpow_base_pos (K := K) hb k
  calc (⌊x / (b : K) ^ k⌋ : K) * (b : K) ^ k ≤ x / (b : K) ^ k * (b : K) ^ k :=
        mul_le_mul_of_nonneg_right (Int.floor_le _) hs.le
    _ = x := div_mul_cancel₀ x hs.ne'

theorem lt_truncMult_add (hb : 1 < b) {k : ℤ} {x : K} (hx : 0 ≤ x) :
    x < truncMult b k x + (b : K) ^ k := by
  rw [truncMult_of_nonneg hx]
  have hs := zpow_base_pos (K := K) hb k
  calc x = x / (b : K) ^ k * (b : K) ^ k := (div_mul_cancel₀ x hs.ne').symm
    _ < ((⌊x / (b : K) ^ k⌋ : K) + 1) * (b : K) ^ k :=
        mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hs
    _ = _ := by ring

/-- The truncation is the largest multiple of `b ^ k` that is at most `x`. -/
theorem le_truncMult (hb : 1 < b) {k : ℤ} {x y : K} (hx : 0 ≤ x) (hy : Mult b k y)
    (h : y ≤ x) : y ≤ truncMult b k x := by
  have h1 := lt_truncMult_add (k := k) hb hx
  exact Mult.le_of_lt_add hb (truncMult_mult k x) hy (by linarith)

theorem truncMult_eq (hb : 1 < b) {k : ℤ} {x M : K} (hx : 0 ≤ x) (hM : Mult b k M)
    (h1 : M ≤ x) (h2 : x < M + (b : K) ^ k) : truncMult b k x = M :=
  le_antisymm (Mult.le_of_lt_add hb hM (truncMult_mult k x)
    ((truncMult_le hb hx).trans_lt h2)) (le_truncMult hb hx hM h1)

theorem truncMult_of_mult (hb : 1 < b) {k : ℤ} {x : K} (hx : Mult b k x) :
    truncMult b k x = x := by
  rcases le_total 0 x with h | h
  · exact truncMult_eq hb h hx le_rfl (by linarith [zpow_base_pos (K := K) hb k])
  · have h' : 0 ≤ -x := by linarith
    have := truncMult_eq hb h' hx.neg le_rfl (by linarith [zpow_base_pos (K := K) hb k])
    rw [truncMult_neg] at this
    linarith

theorem truncMult_mono (hb : 1 < b) {k : ℤ} {x y : K} (hx : 0 ≤ x) (h : x ≤ y) :
    truncMult b k x ≤ truncMult b k y :=
  le_truncMult hb (hx.trans h) (truncMult_mult k x) ((truncMult_le hb hx).trans h)

theorem abs_truncMult_le (hb : 1 < b) (k : ℤ) (x : K) : |truncMult b k x| ≤ |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (truncMult_nonneg hb h)]
    exact truncMult_le hb h
  · have h' : 0 ≤ -x := by linarith
    have a1 := truncMult_nonneg (k := k) hb h'
    have a2 := truncMult_le (k := k) hb h'
    rw [truncMult_neg] at a1 a2
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
    linarith

theorem abs_sub_truncMult_lt (hb : 1 < b) (k : ℤ) (x : K) :
    |x - truncMult b k x| < (b : K) ^ k := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg (by linarith [truncMult_le (k := k) hb h])]
    linarith [lt_truncMult_add (k := k) hb h]
  · have h' : 0 ≤ -x := by linarith
    have a1 := truncMult_le (k := k) hb h'
    have a2 := lt_truncMult_add (k := k) hb h'
    rw [truncMult_neg] at a1 a2
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Truncation commutes with scaling by a power of the base. -/
theorem truncMult_mul_zpow (hb : 1 < b) (k i : ℤ) (x : K) :
    truncMult b (k + i) (x * (b : K) ^ i) = truncMult b k x * (b : K) ^ i := by
  have hi := zpow_base_pos (K := K) hb i
  have key : ∀ y : K, 0 ≤ y →
      truncMult b (k + i) (y * (b : K) ^ i) = truncMult b k y * (b : K) ^ i := by
    intro y hy
    rw [truncMult_of_nonneg (mul_nonneg hy hi.le), truncMult_of_nonneg hy, zpow_add_base hb,
      mul_div_mul_right _ _ hi.ne']
    ring
  rcases le_total 0 x with h | h
  · exact key x h
  · have := key (-x) (by linarith)
    rw [neg_mul, truncMult_neg, truncMult_neg] at this
    linarith

/-! ### Truncation to `p` significant digits -/

/-- `x` truncated toward zero to `p` significant digits in base `b`. -/
def truncTo (b p : ℕ) (x : K) : K := truncMult b (expo b x - p) x

variable {p : ℕ}

omit [IsStrictOrderedRing K] in
@[simp] theorem truncTo_zero : truncTo b p (0 : K) = 0 := truncMult_zero _

theorem truncTo_neg (x : K) : truncTo b p (-x) = -truncTo b p x := by
  rw [truncTo, expo_neg, truncMult_neg, truncTo]

omit [IsStrictOrderedRing K] in
theorem truncTo_mult (x : K) : Mult b (expo b x - p) (truncTo b p x) := truncMult_mult _ x

theorem abs_truncTo_le (hb : 1 < b) (x : K) : |truncTo b p x| ≤ |x| := abs_truncMult_le hb _ x

theorem abs_sub_truncTo_lt (hb : 1 < b) (x : K) :
    |x - truncTo b p x| < (b : K) ^ (expo b x - p) := abs_sub_truncMult_lt hb _ x

theorem truncTo_isFP (hb : 1 < b) (x : K) : IsFP b p (truncTo b p x) := by
  by_cases hx : x = 0
  · rw [hx, truncTo_zero]
    exact isFP_zero hb
  refine isFP_of_mult hb (truncTo_mult x) ?_
  rw [sub_add_cancel]
  exact (abs_truncTo_le hb x).trans_lt (expo_spec hb hx).2

theorem truncTo_of_isFP (hb : 1 < b) {x : K} (hx : IsFP b p x) : truncTo b p x = x := by
  by_cases h0 : x = 0
  · rw [h0, truncTo_zero]
  exact truncMult_of_mult hb (hx.mult hb (by rw [sub_add_cancel]; exact (expo_spec hb h0).1))

/-- For `x > 0`, the truncation is at least `b ^ (e - 1)`, where `e` is the exponent of `x`. -/
theorem zpow_le_truncTo (hb : 1 < b) (hp : 1 ≤ p) {x : K} (hx : 0 < x) :
    (b : K) ^ (expo b x - 1) ≤ truncTo b p x := by
  have h1 := (expo_spec hb hx.ne').1
  rw [abs_of_pos hx] at h1
  exact le_truncMult hb hx.le (mult_zpow hb (by omega)) h1

theorem truncTo_pos (hb : 1 < b) (hp : 1 ≤ p) {x : K} (hx : 0 < x) : 0 < truncTo b p x :=
  (zpow_base_pos hb _).trans_le (zpow_le_truncTo hb hp hx)

theorem truncTo_eq_zero_iff (hb : 1 < b) (hp : 1 ≤ p) {x : K} : truncTo b p x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, truncTo_zero]⟩
  by_contra hx
  rcases lt_or_gt_of_ne hx with h' | h'
  · have := truncTo_pos (p := p) hb hp (neg_pos.2 h')
    rw [truncTo_neg, h] at this
    simp at this
  · have := truncTo_pos (p := p) hb hp h'
    rw [h] at this
    exact lt_irrefl _ this

theorem truncTo_le (hb : 1 < b) {x : K} (hx : 0 ≤ x) : truncTo b p x ≤ x := truncMult_le hb hx

theorem truncTo_nonneg (hb : 1 < b) {x : K} (hx : 0 ≤ x) : 0 ≤ truncTo b p x :=
  truncMult_nonneg hb hx

theorem lt_truncTo_add (hb : 1 < b) {x : K} (hx : 0 ≤ x) :
    x < truncTo b p x + (b : K) ^ (expo b x - p) := lt_truncMult_add hb hx

/-- Truncation is monotone on nonnegative numbers. -/
theorem truncTo_mono (hb : 1 < b) (hp : 1 ≤ p) {x y : K} (hx : 0 ≤ x) (h : x ≤ y) :
    truncTo b p x ≤ truncTo b p y := by
  rcases hx.lt_or_eq with hx | hx
  · have hy : 0 < y := hx.trans_le h
    have he := expo_le_expo (y := y) hb hx.ne' (by rw [abs_of_pos hx, abs_of_pos hy]; exact h)
    rcases he.lt_or_eq with he | he
    · have h1 := truncTo_le (p := p) hb hx.le
      have h2 := (expo_spec hb hx.ne').2
      rw [abs_of_pos hx] at h2
      have h3 := zpow_le_truncTo (p := p) hb hp hy
      have h4 : (b : K) ^ expo b x ≤ (b : K) ^ (expo b y - 1) := zpow_base_mono hb (by omega)
      linarith
    · show truncMult b (expo b x - p) x ≤ truncMult b (expo b y - p) y
      rw [he]
      exact truncMult_mono hb hx.le h
  · rw [← hx, truncTo_zero]
    exact truncTo_nonneg hb (hx ▸ h)

/-- The truncation of a nonnegative multiple of `b ^ j` does not change when less than `b ^ j`
is added, provided the cut is at `b ^ j` or above. -/
theorem truncMult_add_small (hb : 1 < b) {j m : ℤ} (hjm : j ≤ m) {s γ : K} (hs : 0 ≤ s)
    (hsm : Mult b j s) (hγ : 0 ≤ γ) (hγj : γ < (b : K) ^ j) :
    truncMult b m (s + γ) = truncMult b m s := by
  have h1 := truncMult_le (k := m) hb hs
  have h2 := lt_truncMult_add (k := m) hb hs
  have h3 : Mult b j (truncMult b m s + (b : K) ^ m) :=
    ((truncMult_mult m s).mono hb hjm).add (mult_zpow hb hjm)
  have h4 : s + (b : K) ^ j ≤ truncMult b m s + (b : K) ^ m := by
    have := Mult.le_sub_of_lt hb h3 hsm h2
    linarith
  exact truncMult_eq hb (by linarith) (truncMult_mult m s) (by linarith) (by linarith)

/-! ### Double-precision numbers and exact splits -/

/-- A double-precision number: a pair `(u_m, u_l)` of single-precision parts, the most and the
least significant part. -/
structure Double (K : Type*) where
  /-- The most significant part `u_m`. -/
  hi : K
  /-- The least significant part `u_l`, already scaled. -/
  lo : K

/-- The value `u_m + u_l` of a double-precision number. -/
def Double.val (u : Double K) : K := u.hi + u.lo

/-- The split of `x` into its leading `n` digits and the rest. -/
def split (b n : ℕ) (x : K) : Double K := ⟨truncTo b n x, x - truncTo b n x⟩

variable {n : ℕ}

omit [IsStrictOrderedRing K] in
@[simp] theorem split_val (x : K) : (split b n x).val = x := by
  simp [split, Double.val]

theorem isFP_split_hi (hb : 1 < b) (x : K) : IsFP b n (split b n x).hi := truncTo_isFP hb x

/-- The low part is less than one unit in the `n`-th place of `x`. -/
theorem abs_split_lo_lt (hb : 1 < b) (x : K) :
    |(split b n x).lo| < (b : K) ^ (expo b x - n) := abs_sub_truncTo_lt hb x

/-- The low part of an `(n + m)`-digit number is an `m`-digit number. -/
theorem isFP_split_lo (hb : 1 < b) {m : ℕ} {x : K} (hx : IsFP b (n + m) x) :
    IsFP b m (split b n x).lo := by
  by_cases h0 : x = 0
  · simp only [split, h0, truncTo_zero, sub_zero]
    exact isFP_zero hb
  have h1 := (expo_spec hb h0).1
  have hxm : Mult b (expo b x - (n + m : ℕ)) x :=
    hx.mult hb (by rw [sub_add_cancel]; exact h1)
  have htm : Mult b (expo b x - (n + m : ℕ)) (truncTo b n x) :=
    (truncTo_mult x).mono hb (by push_cast; omega)
  refine isFP_of_mult hb (hxm.sub htm) ?_
  rw [show expo b x - ((n + m : ℕ) : ℤ) + (m : ℤ) = expo b x - n by push_cast; ring]
  exact abs_split_lo_lt hb x

/-- The product of a `p`-digit and a `q`-digit number has at most `p + q` digits. -/
theorem isFP_mul (hb : 1 < b) {q : ℕ} {u v : K} (hu : IsFP b p u) (hv : IsFP b q v) :
    IsFP b (p + q) (u * v) := by
  obtain ⟨m₁, j₁, h₁, rfl⟩ := hu
  obtain ⟨m₂, j₂, h₂, rfl⟩ := hv
  refine ⟨m₁ * m₂, j₁ + j₂, ?_, by rw [zpow_add_base hb]; push_cast; ring⟩
  rw [abs_mul, pow_add]
  exact mul_lt_mul'' h₁ h₂ (abs_nonneg _) (abs_nonneg _)

/-- The product of two `n`-digit words splits exactly into a high word and a low word, as the
instruction `MUL` leaves it in registers A and X. -/
theorem mul_split (hb : 1 < b) {u v : K} (hu : IsFP b n u) (hv : IsFP b n v) :
    (split b n (u * v)).val = u * v ∧ IsFP b n (split b n (u * v)).hi ∧
      IsFP b n (split b n (u * v)).lo :=
  ⟨split_val _, isFP_split_hi hb _, isFP_split_lo hb (isFP_mul hb hu hv)⟩

/-- The rounding error of a product of two `p`-digit numbers is a `p`-digit number, so that
`u v = (u ⊗ v) + r` exactly with a floating point `r`: the identity behind 2Product. -/
theorem isFP_mul_sub_roundTo (hb : 1 < b) {u v : K} (hu : IsFP b p u) (hv : IsFP b p v) :
    IsFP b p (u * v - roundTo b p (u * v)) := by
  by_cases h0 : u * v = 0
  · rw [h0, roundTo_zero, sub_zero]
    exact isFP_zero hb
  have h1 := (expo_spec hb h0).1
  have hxm : Mult b (expo b (u * v) - (p + p : ℕ)) (u * v) :=
    (isFP_mul hb hu hv).mult hb (by rw [sub_add_cancel]; exact h1)
  have hrm : Mult b (expo b (u * v) - (p + p : ℕ)) (roundTo b p (u * v)) :=
    (roundTo_mult (u * v)).mono hb (by push_cast; omega)
  refine isFP_of_mult hb (hxm.sub hrm) ?_
  rw [show expo b (u * v) - ((p + p : ℕ) : ℤ) + (p : ℤ) = expo b (u * v) - p by push_cast; ring,
    abs_sub_comm]
  have h2 := abs_roundTo_sub_le_ulp (p := p) hb (u * v)
  have h3 := zpow_base_pos (K := K) hb (expo b (u * v) - p)
  linarith

/-- The pair `(w, r)` with `w = u ⊕ v` and `r = (u ⊖ w) ⊕ v` of Theorem 4.2.2C. -/
def fastTwoSum (b p : ℕ) (u v : K) : Double K :=
  ⟨fadd b p u v, fadd b p (fsub b p u (fadd b p u v)) v⟩

/-- For `b ≤ 3` and `|u| ≥ |v|`, the pair `(w, r)` holds the exact sum `u + v`. -/
theorem fastTwoSum_val (hb : 1 < b) (hb3 : b ≤ 3) (hp : 1 ≤ p) {u v : K} (hu : IsFP b p u)
    (hv : IsFP b p v) (huv : |v| ≤ |u|) : (fastTwoSum b p u v).val = u + v :=
  (thmC hb hb3 hp hu hv huv).symm

/-- The low part of the pair is at most half a unit in the last place of the sum. -/
theorem abs_fastTwoSum_lo_le (hb : 1 < b) (hb3 : b ≤ 3) (hp : 1 ≤ p) {u v : K}
    (hu : IsFP b p u) (hv : IsFP b p v) (huv : |v| ≤ |u|) :
    |(fastTwoSum b p u v).lo| ≤ (b : K) ^ (expo b (u + v) - p) / 2 := by
  have h := fastTwoSum_val hb hb3 hp hu hv huv
  have : (fastTwoSum b p u v).lo = -(roundTo b p (u + v) - (u + v)) := by
    unfold Double.val at h
    simp only [fastTwoSum, fadd] at h ⊢
    linarith
  rw [this, abs_neg]
  exact abs_roundTo_sub_le_ulp hb (u + v)

/-! ### Program A: double-precision addition -/

variable {P g : ℕ}

/-- Program A on operands with `|u| ≥ |v|`: `v` is aligned with `u` in an accumulator that keeps
the digits of `u` and `g` more places, the digits shifted out are lost, and the exact sum of `u`
and the aligned `v` is normalized and truncated to `P` digits. -/
def daddCore (b P g : ℕ) (u v : K) : K := truncTo b P (u + truncMult b (expo b u - P - g) v)

/-- Program A: the operands are swapped first when `|u| < |v|`. -/
def dadd (b P g : ℕ) (u v : K) : K :=
  if |u| < |v| then daddCore b P g v u else daddCore b P g u v

theorem daddCore_neg (u v : K) : daddCore b P g (-u) (-v) = -daddCore b P g u v := by
  rw [daddCore, daddCore, expo_neg, truncMult_neg, ← neg_add, truncTo_neg]

theorem abs_daddCore_neg_sub (u v : K) :
    |daddCore b P g (-u) (-v) - (-u + -v)| = |daddCore b P g u v - (u + v)| := by
  rw [daddCore_neg, ← abs_neg]
  congr 1
  ring

/-- Operands of the same sign: the only error is the final truncation, less than one unit in the
last place of the result. -/
theorem daddCore_same_sign (hb : 1 < b) {u v : K} (hu : IsFP b P u) (hu0 : 0 < u) (hv : 0 ≤ v) :
    |daddCore b P g u v - (u + v)| < (b : K) ^ (1 - (P : ℤ)) * (u + v) := by
  unfold daddCore
  obtain ⟨hE1, -⟩ := expo_spec hb hu0.ne'
  rw [abs_of_pos hu0] at hE1
  set k := expo b u - P - g with hk
  have hum : Mult b k u :=
    (hu.mult (k := expo b u - P) hb (by rw [sub_add_cancel, abs_of_pos hu0]; exact hE1)).mono hb
      (by omega)
  have hv1 := truncMult_nonneg (k := k) hb hv
  have hv2 := truncMult_le (k := k) hb hv
  have hv3 := lt_truncMult_add (k := k) hb hv
  set s := u + truncMult b k v with hs
  have hs0 : 0 < s := by linarith
  have hsm : Mult b k s := hum.add (truncMult_mult k v)
  have hes : expo b u ≤ expo b s :=
    expo_le_expo hb hu0.ne' (by rw [abs_of_pos hu0, abs_of_pos hs0]; linarith)
  obtain ⟨hS1, -⟩ := expo_spec hb hs0.ne'
  rw [abs_of_pos hs0] at hS1
  have hR1 := truncTo_le (p := P) hb hs0.le
  have hR2 := lt_truncTo_add (p := P) hb hs0.le
  have hRm : Mult b k (truncTo b P s + (b : K) ^ (expo b s - P)) :=
    ((truncTo_mult s).mono hb (by omega)).add (mult_zpow hb (by omega))
  have hgap := Mult.le_sub_of_lt hb hRm hsm hR2
  have hpos := zpow_base_pos (K := K) hb (expo b s - P)
  have hpow : (b : K) ^ (expo b s - P) ≤ (b : K) ^ (1 - (P : ℤ)) * (u + v) := by
    rw [show expo b s - (P : ℤ) = (1 - P) + (expo b s - 1) by ring, zpow_add_base hb]
    exact mul_le_mul_of_nonneg_left (by linarith) (zpow_base_pos hb _).le
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- Operands of opposite signs, Program A: the digits of `v` shifted out of the accumulator are
the only error, and it is at most `b - 1` times the exact sum. -/
theorem daddCore_opp_sign (hb : 1 < b) (hP : 2 ≤ P) {u v : K} (hu : IsFP b P u)
    (hv : IsFP b P v) (hu0 : 0 < u) (hv0 : v < 0) (hvu : -v ≤ u) :
    |daddCore b P 0 u v - (u + v)| ≤ ((b : K) - 1) * (u + v) := by
  unfold daddCore
  obtain ⟨hE1, hE2⟩ := expo_spec hb hu0.ne'
  rw [abs_of_pos hu0] at hE1 hE2
  rw [Nat.cast_zero, sub_zero]
  set k := expo b u - P with hk
  have hum : Mult b k u := hu.mult hb (by rw [hk, sub_add_cancel, abs_of_pos hu0]; exact hE1)
  have hw : 0 ≤ -v := by linarith
  have h1 := truncMult_le (k := k) hb hw
  have h2 := lt_truncMult_add (k := k) hb hw
  have h3 := truncMult_nonneg (k := k) hb hw
  rw [truncMult_neg] at h1 h2 h3
  have hsm : Mult b k (u + truncMult b k v) := hum.add (truncMult_mult k v)
  have hs : IsFP b P (u + truncMult b k v) := by
    refine isFP_of_mult hb hsm ?_
    rw [hk, sub_add_cancel, abs_of_nonneg (by linarith)]
    linarith
  rw [truncTo_of_isFP hb hs, abs_of_nonneg (by linarith)]
  have hk0 := zpow_base_pos (K := K) hb k
  by_cases hc : (b : K) ^ k ≤ u + v
  · have hb1 : (1 : K) ≤ (b : K) - 1 := by linarith [two_le_base (K := K) hb]
    have := le_mul_of_one_le_left (by linarith : (0 : K) ≤ u + v) hb1
    linarith
  · push Not at hc
    have hk2 : (b : K) ^ k ≤ (b : K) ^ (expo b u - 2) := zpow_base_mono hb (by omega)
    have hE : (b : K) ^ (expo b u - 1) = b * (b : K) ^ (expo b u - 2) := by
      rw [zpow_eq_mul_pred hb (expo b u - 1), show expo b u - 1 - 1 = expo b u - 2 by ring]
    have hX := zpow_base_pos (K := K) hb (expo b u - 2)
    have h2X : 2 * (b : K) ^ (expo b u - 2) ≤ b * (b : K) ^ (expo b u - 2) :=
      mul_le_mul_of_nonneg_right (two_le_base hb) hX.le
    have hv2 : (b : K) ^ (k - 1 + P - 1) ≤ |v| := by
      rw [show k - 1 + (P : ℤ) - 1 = expo b u - 2 by omega, abs_of_neg hv0]
      linarith
    have hvm : Mult b (k - 1) v := hv.mult hb hv2
    have hum1 : Mult b (k - 1) u := hum.mono hb (by omega)
    have hdm : Mult b (k - 1) (truncMult b k v - v) :=
      ((truncMult_mult k v).mono hb (by omega)).sub hvm
    have hd2 : truncMult b k v - v ≤ (b : K) ^ k - (b : K) ^ (k - 1) :=
      Mult.le_sub_of_lt hb (mult_zpow hb (by omega)) hdm (by linarith)
    have hpow : (b : K) ^ k = b * (b : K) ^ (k - 1) := zpow_eq_mul_pred hb k
    rcases (show (0 : K) ≤ u + v by linarith).lt_or_eq with hpos | hzero
    · have h4 := Mult.le_of_pos hb (hum1.add hvm) hpos
      have h5 : ((b : K) - 1) * (b : K) ^ (k - 1) ≤ ((b : K) - 1) * (u + v) :=
        mul_le_mul_of_nonneg_left h4 (by linarith [one_lt_base (K := K) hb])
      linarith
    · have hv' : truncMult b k v = v :=
        truncMult_of_mult hb (by rw [show v = -u by linarith]; exact hum.neg)
      rw [hv', ← hzero]
      simp

/-- Operands of opposite signs with one guard digit in the accumulator (exercise 5): the
relative error is less than `b ^ (1 - P)`. -/
theorem daddCore_opp_sign_guard (hb : 1 < b) (hP : 1 ≤ P) {u v : K} (hu : IsFP b P u)
    (hv : IsFP b P v) (hu0 : 0 < u) (hv0 : v < 0) (hvu : -v ≤ u) (hne : u + v ≠ 0) :
    |daddCore b P 1 u v - (u + v)| < (b : K) ^ (1 - (P : ℤ)) * (u + v) := by
  unfold daddCore
  obtain ⟨hE1, hE2⟩ := expo_spec hb hu0.ne'
  rw [abs_of_pos hu0] at hE1 hE2
  rw [Nat.cast_one]
  set k := expo b u - P - 1 with hk
  have hum : Mult b k u :=
    (hu.mult (k := expo b u - P) hb (by rw [sub_add_cancel, abs_of_pos hu0]; exact hE1)).mono hb
      (by omega)
  have hw : 0 ≤ -v := by linarith
  have h1 := truncMult_le (k := k) hb hw
  have h2 := lt_truncMult_add (k := k) hb hw
  have h3 := truncMult_nonneg (k := k) hb hw
  rw [truncMult_neg] at h1 h2 h3
  have hpos : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm hne)
  have hsm : Mult b k (u + truncMult b k v) := hum.add (truncMult_mult k v)
  have hc0 := zpow_base_pos (K := K) hb (1 - (P : ℤ))
  have hkP : (b : K) ^ (expo b u - P) = (b : K) ^ (1 - (P : ℤ)) * (b : K) ^ (expo b u - 1) := by
    rw [← zpow_add_base hb]
    congr 1
    ring
  have hkk : (b : K) ^ k = (b : K) ^ (1 - (P : ℤ)) * (b : K) ^ (expo b u - 2) := by
    rw [← zpow_add_base hb, hk]
    congr 1
    ring
  by_cases hc : (b : K) ^ (expo b u - 1) ≤ u + v
  · have hs0 : 0 < u + truncMult b k v := by linarith [zpow_base_pos (K := K) hb (expo b u - 1)]
    have hes : expo b (u + truncMult b k v) = expo b u :=
      expo_eq hb (by rw [abs_of_pos hs0]; linarith) (by rw [abs_of_pos hs0]; linarith)
    have hR1 := truncTo_le (p := P) hb hs0.le
    have hR2 := lt_truncTo_add (p := P) hb hs0.le
    rw [hes] at hR2
    have hk1 : (b : K) ^ k < (b : K) ^ (expo b u - P) := zpow_base_strictMono hb (by omega)
    have h4 : (b : K) ^ (1 - (P : ℤ)) * (b : K) ^ (expo b u - 1) ≤
        (b : K) ^ (1 - (P : ℤ)) * (u + v) := mul_le_mul_of_nonneg_left hc hc0.le
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  · push Not at hc
    have hs0 : 0 ≤ u + truncMult b k v := by linarith
    have hsle : u + truncMult b k v ≤ (b : K) ^ (expo b u - 1) :=
      Mult.le_of_lt_add hb (mult_zpow hb (by omega)) hsm (by linarith)
    have hs : IsFP b P (u + truncMult b k v) := by
      refine isFP_of_mult_le hb hP hsm ?_
      rw [abs_of_nonneg hs0, show k + (P : ℤ) = expo b u - 1 by omega]
      exact hsle
    rw [truncTo_of_isFP hb hs, abs_of_nonneg (by linarith)]
    by_cases hd : truncMult b k v = v
    · rw [hd, sub_self]
      exact mul_pos hc0 hpos
    · have hvsmall : |v| < (b : K) ^ (expo b u - 2) := by
        by_contra hcon
        push Not at hcon
        exact hd (truncMult_of_mult hb (hv.mult hb
          (by rw [show k + (P : ℤ) - 1 = expo b u - 2 by omega]; exact hcon)))
      rw [abs_of_neg hv0] at hvsmall
      have hE : (b : K) ^ (expo b u - 1) = b * (b : K) ^ (expo b u - 2) := by
        rw [zpow_eq_mul_pred hb (expo b u - 1), show expo b u - 1 - 1 = expo b u - 2 by ring]
      have hX := zpow_base_pos (K := K) hb (expo b u - 2)
      have h2X : 2 * (b : K) ^ (expo b u - 2) ≤ b * (b : K) ^ (expo b u - 2) :=
        mul_le_mul_of_nonneg_right (two_le_base hb) hX.le
      have h4 : (b : K) ^ (expo b u - 2) ≤ u + v := by linarith
      have h5 : (b : K) ^ (1 - (P : ℤ)) * (b : K) ^ (expo b u - 2) ≤
          (b : K) ^ (1 - (P : ℤ)) * (u + v) := mul_le_mul_of_nonneg_left h4 hc0.le
      linarith

/-- Exercise 7, addition: for operands with `|v| ≤ |u|`, the relative error of Program A is at
most `b - 1`. -/
theorem daddCore_rel_err (hb : 1 < b) (hP : 2 ≤ P) {u v : K} (hu : IsFP b P u)
    (hv : IsFP b P v) (huv : |v| ≤ |u|) :
    |daddCore b P 0 u v - (u + v)| ≤ ((b : K) - 1) * |u + v| := by
  have key : ∀ u v : K, IsFP b P u → IsFP b P v → 0 < u → |v| ≤ u →
      |daddCore b P 0 u v - (u + v)| ≤ ((b : K) - 1) * |u + v| := by
    intro u v hu hv hu0 huv
    have hs : 0 ≤ u + v := by linarith [neg_abs_le v]
    rw [abs_of_nonneg hs]
    rcases le_or_gt 0 v with hv0 | hv0
    · have h := daddCore_same_sign (g := 0) hb hu hu0 hv0
      have h1 : (b : K) ^ (1 - (P : ℤ)) ≤ 1 := by
        have := zpow_base_mono (K := K) hb (show 1 - (P : ℤ) ≤ 0 by omega)
        rwa [zpow_zero] at this
      have h2 : (1 : K) ≤ (b : K) - 1 := by linarith [two_le_base (K := K) hb]
      have h3 : (b : K) ^ (1 - (P : ℤ)) * (u + v) ≤ ((b : K) - 1) * (u + v) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hs
      linarith [le_abs_self (daddCore b P 0 u v - (u + v))]
    · exact daddCore_opp_sign hb hP hu hv hu0 hv0 (by rw [abs_of_neg hv0] at huv; exact huv)
  rcases lt_trichotomy u 0 with h | h | h
  · have := key (-u) (-v) hu.neg hv.neg (by linarith)
      (by rw [abs_neg, ← abs_of_neg h]; exact huv)
    rwa [abs_daddCore_neg_sub, show -u + -v = -(u + v) by ring, abs_neg] at this
  · subst h
    have hv0 : v = 0 := abs_nonpos_iff.1 (by simpa using huv)
    subst hv0
    simp [daddCore]
  · exact key u v hu hv h (by rwa [abs_of_pos h] at huv)

/-- Exercise 7, addition: the relative error of Program A is at most `b - 1`. -/
theorem dadd_rel_err (hb : 1 < b) (hP : 2 ≤ P) {u v : K} (hu : IsFP b P u) (hv : IsFP b P v) :
    |dadd b P 0 u v - (u + v)| ≤ ((b : K) - 1) * |u + v| := by
  unfold dadd
  split_ifs with h
  · rw [add_comm u v]
    exact daddCore_rel_err hb hP hv hu h.le
  · exact daddCore_rel_err hb hP hu hv (not_lt.1 h)

/-- Exercise 8, addition: with one guard digit, for `|v| ≤ |u|` and a nonzero sum, the relative
error is less than `b ^ (1 - P)`. -/
theorem daddCore_rel_err_guard (hb : 1 < b) (hP : 1 ≤ P) {u v : K} (hu : IsFP b P u)
    (hv : IsFP b P v) (huv : |v| ≤ |u|) (hne : u + v ≠ 0) :
    |daddCore b P 1 u v - (u + v)| < (b : K) ^ (1 - (P : ℤ)) * |u + v| := by
  have key : ∀ u v : K, IsFP b P u → IsFP b P v → 0 < u → |v| ≤ u → u + v ≠ 0 →
      |daddCore b P 1 u v - (u + v)| < (b : K) ^ (1 - (P : ℤ)) * |u + v| := by
    intro u v hu hv hu0 huv hne
    have hs : 0 ≤ u + v := by linarith [neg_abs_le v]
    rw [abs_of_nonneg hs]
    rcases le_or_gt 0 v with hv0 | hv0
    · exact daddCore_same_sign hb hu hu0 hv0
    · exact daddCore_opp_sign_guard hb hP hu hv hu0 hv0
        (by rw [abs_of_neg hv0] at huv; exact huv) hne
  rcases lt_trichotomy u 0 with h | h | h
  · have := key (-u) (-v) hu.neg hv.neg (by linarith)
      (by rw [abs_neg, ← abs_of_neg h]; exact huv) (by intro h0; apply hne; linarith)
    rwa [abs_daddCore_neg_sub, show -u + -v = -(u + v) by ring, abs_neg] at this
  · subst h
    have hv0 : v = 0 := abs_nonpos_iff.1 (by simpa using huv)
    exact absurd (by rw [hv0, add_zero]) hne
  · exact key u v hu hv h (by rwa [abs_of_pos h] at huv) hne

/-- Exercise 8, addition: the relative error of Program A with one guard digit is less than
`b ^ (1 - P)`. -/
theorem dadd_rel_err_guard (hb : 1 < b) (hP : 1 ≤ P) {u v : K} (hu : IsFP b P u)
    (hv : IsFP b P v) (hne : u + v ≠ 0) :
    |dadd b P 1 u v - (u + v)| < (b : K) ^ (1 - (P : ℤ)) * |u + v| := by
  unfold dadd
  split_ifs with h
  · rw [add_comm u v]
    exact daddCore_rel_err_guard hb hP hv hu h.le (by rwa [add_comm])
  · exact daddCore_rel_err_guard hb hP hu hv (not_lt.1 h) hne

/-! ### Program M: double-precision multiplication -/

/-- The partial products of Fig. 4 for operands with exponents `e_u` and `e_v`, each cut at the
vertical line, that is, truncated to a multiple of `b ^ (e_u + e_v + 1 - 2 n - g)`; the product
`u_l v_l` of the low parts is dropped. Here `u_m` and `v_m` are the leading `n` digits. -/
def dmulSum (b n g : ℕ) (u v : K) : K :=
  truncMult b (expo b u + expo b v + 1 - 2 * n - g) (truncTo b n u * truncTo b n v) +
    truncMult b (expo b u + expo b v + 1 - 2 * n - g) (truncTo b n u * (v - truncTo b n v)) +
    truncMult b (expo b u + expo b v + 1 - 2 * n - g) ((u - truncTo b n u) * truncTo b n v)

/-- Program M: the sum of the partial products, normalized and truncated to `P` digits. -/
def dmul (b n P g : ℕ) (u v : K) : K := truncTo b P (dmulSum b n g u v)

theorem dmul_neg_left (u v : K) : dmul b n P g (-u) v = -dmul b n P g u v := by
  have h : -u - truncTo b n (-u) = -(u - truncTo b n u) := by rw [truncTo_neg]; ring
  unfold dmul dmulSum
  rw [h, expo_neg, truncTo_neg]
  simp only [neg_mul, truncMult_neg]
  rw [show ∀ x y z : K, -x + -y + -z = -(x + y + z) by intros; ring, truncTo_neg]

theorem dmul_neg_right (u v : K) : dmul b n P g u (-v) = -dmul b n P g u v := by
  have h : -v - truncTo b n (-v) = -(v - truncTo b n v) := by rw [truncTo_neg]; ring
  unfold dmul dmulSum
  rw [h, expo_neg, truncTo_neg]
  simp only [mul_neg, truncMult_neg]
  rw [show ∀ x y z : K, -x + -y + -z = -(x + y + z) by intros; ring, truncTo_neg]

/-- The error of Program M depends only on the magnitudes of the operands. -/
theorem abs_dmul_sub_abs (u v : K) :
    |dmul b n P g (|u|) (|v|) - (|u| * |v|)| = |dmul b n P g u v - u * v| := by
  rcases abs_choice u with hu | hu <;> rcases abs_choice v with hv | hv <;> rw [hu, hv]
  · rw [dmul_neg_right, ← abs_neg]
    congr 1
    ring
  · rw [dmul_neg_left, ← abs_neg]
    congr 1
    ring
  · rw [dmul_neg_left, dmul_neg_right, neg_neg]
    congr 1
    ring

/-- The sum of the cut partial products: a multiple of `b ^ j` for the cut `j`, at least
`b ^ (e_u + e_v - 2)`, at most `u v`, and less than three units of the cut below `u v`. -/
theorem dmulSum_bounds (hb : 1 < b) (hn : 2 ≤ n) (hg : g ≤ 1) {u v : K} (hu : 0 < u)
    (hv : 0 < v) :
    Mult b (expo b u + expo b v + 1 - 2 * n - g) (dmulSum b n g u v) ∧
      (b : K) ^ (expo b u + expo b v - 2) ≤ dmulSum b n g u v ∧
      dmulSum b n g u v ≤ u * v ∧
      u * v < dmulSum b n g u v + 3 * (b : K) ^ (expo b u + expo b v + 1 - 2 * n - g) := by
  unfold dmulSum
  set j := expo b u + expo b v + 1 - 2 * (n : ℤ) - g with hj
  have hn1 : 1 ≤ n := by omega
  have hu1 := zpow_le_truncTo (p := n) hb hn1 hu
  have hu2 := truncTo_le (p := n) hb hu.le
  have hu3 := lt_truncTo_add (p := n) hb hu.le
  have hv1 := zpow_le_truncTo (p := n) hb hn1 hv
  have hv2 := truncTo_le (p := n) hb hv.le
  have hv3 := lt_truncTo_add (p := n) hb hv.le
  have hAm : Mult b (expo b u - n + (expo b v - n)) (truncTo b n u * truncTo b n v) :=
    Mult.mul hb (truncTo_mult u) (truncTo_mult v)
  set um := truncTo b n u with hum
  set vm := truncTo b n v with hvm
  have hum0 : 0 < um := (zpow_base_pos hb _).trans_le hu1
  have hvm0 : 0 < vm := (zpow_base_pos hb _).trans_le hv1
  have hm : (b : K) ^ (expo b u - n + (expo b v - n)) =
      (b : K) ^ (expo b u - n) * (b : K) ^ (expo b v - n) := zpow_add_base hb _ _
  have hmj : expo b u - n + (expo b v - n) ≤ j := by omega
  have hA0 : 0 ≤ um * vm := by positivity
  have hB0 : 0 ≤ um * (v - vm) := mul_nonneg hum0.le (by linarith)
  have hC0 : 0 ≤ (u - um) * vm := mul_nonneg (by linarith) hvm0.le
  have hA1 := truncMult_le (k := j) hb hA0
  have hB1 := truncMult_le (k := j) hb hB0
  have hC1 := truncMult_le (k := j) hb hC0
  have hA2 := lt_truncMult_add (k := j) hb hA0
  have hB2 := lt_truncMult_add (k := j) hb hB0
  have hC2 := lt_truncMult_add (k := j) hb hC0
  have hB3 := truncMult_nonneg (k := j) hb hB0
  have hC3 := truncMult_nonneg (k := j) hb hC0
  have htA : um * vm - truncMult b j (um * vm) ≤
      (b : K) ^ j - (b : K) ^ (expo b u - n + (expo b v - n)) :=
    Mult.le_sub_of_lt hb (mult_zpow hb hmj) (hAm.sub ((truncMult_mult j _).mono hb hmj))
      (by linarith)
  have hD : (u - um) * (v - vm) < (b : K) ^ (expo b u - n + (expo b v - n)) := by
    rw [hm]
    exact mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  have hD0 : 0 ≤ (u - um) * (v - vm) := mul_nonneg (by linarith) (by linarith)
  have hlow : (b : K) ^ (expo b u + expo b v - 2) ≤ truncMult b j (um * vm) := by
    refine le_truncMult hb hA0 (mult_zpow hb (by omega)) ?_
    rw [show expo b u + expo b v - 2 = (expo b u - 1) + (expo b v - 1) by ring, zpow_add_base hb]
    exact mul_le_mul hu1 hv1 (zpow_base_pos hb _).le hum0.le
  have huv : u * v = um * vm + um * (v - vm) + (u - um) * vm + (u - um) * (v - vm) := by ring
  refine ⟨((truncMult_mult j _).add (truncMult_mult j _)).add (truncMult_mult j _),
    by linarith, by linarith, by linarith⟩

/-- The error of Program M: the result is at most `u v`, and below it by less than two units of
the cut plus one unit in the last place of the normalized sum. -/
theorem dmul_sub_lt (hb : 1 < b) (hn : 2 ≤ n) (hg : g ≤ 1) (hP : P + 2 ≤ 2 * n) {u v : K}
    (hu : 0 < u) (hv : 0 < v) :
    dmul b n P g u v ≤ dmulSum b n g u v ∧ dmulSum b n g u v ≤ u * v ∧
      u * v - dmul b n P g u v < 2 * (b : K) ^ (expo b u + expo b v + 1 - 2 * n - g) +
        (b : K) ^ (expo b (dmulSum b n g u v) - P) ∧
      expo b u + expo b v - 1 ≤ expo b (dmulSum b n g u v) ∧
      expo b (dmulSum b n g u v) ≤ expo b u + expo b v := by
  obtain ⟨hSm, hS1, hS2, hS3⟩ := dmulSum_bounds (g := g) hb hn hg hu hv
  unfold dmul
  set S := dmulSum b n g u v
  set j := expo b u + expo b v + 1 - 2 * (n : ℤ) - g with hj
  have hS0 : 0 < S := (zpow_base_pos hb _).trans_le hS1
  obtain ⟨hSe1, hSe2⟩ := expo_spec hb hS0.ne'
  rw [abs_of_pos hS0] at hSe1 hSe2
  have hlo : expo b u + expo b v - 1 ≤ expo b S := by
    have := lt_of_zpow_base_lt hb (hS1.trans_lt hSe2)
    omega
  have hhi : expo b S ≤ expo b u + expo b v := by
    obtain ⟨-, hu2⟩ := expo_spec hb hu.ne'
    obtain ⟨-, hv2⟩ := expo_spec hb hv.ne'
    rw [abs_of_pos hu] at hu2
    rw [abs_of_pos hv] at hv2
    have h1 : S < (b : K) ^ (expo b u + expo b v) := by
      rw [zpow_add_base hb]
      exact hS2.trans_lt (mul_lt_mul'' hu2 hv2 hu.le hv.le)
    have := lt_of_zpow_base_lt hb (hSe1.trans_lt h1)
    omega
  have hjS : j ≤ expo b S - P := by omega
  have hR1 := truncTo_le (p := P) hb hS0.le
  have hR2 := lt_truncTo_add (p := P) hb hS0.le
  have hgap : S - truncTo b P S ≤ (b : K) ^ (expo b S - P) - (b : K) ^ j :=
    Mult.le_sub_of_lt hb (mult_zpow hb hjS) (hSm.sub ((truncTo_mult S).mono hb hjS))
      (by linarith)
  exact ⟨hR1, hS2, by linarith, hlo, hhi⟩

/-- Exercise 7, multiplication: for positive operands the relative error of Program M is less
than `3 b ^ (1 - P)`. -/
theorem dmul_rel_err_pos (hb : 1 < b) (hn : 2 ≤ n) (hg : g ≤ 1) (hP : P + 2 ≤ 2 * n) {u v : K}
    (hu : 0 < u) (hv : 0 < v) :
    |dmul b n P g u v - u * v| < 3 * (b : K) ^ (1 - (P : ℤ)) * (u * v) := by
  obtain ⟨hRS, hSuv, herr, hlo, -⟩ := dmul_sub_lt (P := P) hb hn hg hP hu hv
  have hS0 : 0 < dmulSum b n g u v :=
    (zpow_base_pos hb _).trans_le (dmulSum_bounds (g := g) hb hn hg hu hv).2.1
  obtain ⟨hSe1, -⟩ := expo_spec hb hS0.ne'
  rw [abs_of_pos hS0] at hSe1
  have hj : (b : K) ^ (expo b u + expo b v + 1 - 2 * n - g) ≤
      (b : K) ^ (expo b (dmulSum b n g u v) - P) := zpow_base_mono hb (by omega)
  have hpow : (b : K) ^ (expo b (dmulSum b n g u v) - P) =
      (b : K) ^ (1 - (P : ℤ)) * (b : K) ^ (expo b (dmulSum b n g u v) - 1) := by
    rw [← zpow_add_base hb]
    congr 1
    ring
  have h1 : (b : K) ^ (1 - (P : ℤ)) * (b : K) ^ (expo b (dmulSum b n g u v) - 1) ≤
      (b : K) ^ (1 - (P : ℤ)) * (u * v) :=
    mul_le_mul_of_nonneg_left (hSe1.trans hSuv) (zpow_base_pos hb _).le
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- When the cut lies at least one place below the last place of the normalized result, the
relative error of Program M is less than `(b + 2) b ^ (-P)`. -/
theorem dmul_rel_err_of_cut (hb : 1 < b) (hn : 2 ≤ n) (hg : g ≤ 1) (hP : P + 2 ≤ 2 * n)
    {u v : K} (hu : 0 < u) (hv : 0 < v)
    (hcut : expo b u + expo b v + 1 - 2 * n - g ≤ expo b (dmulSum b n g u v) - 1 - P) :
    |dmul b n P g u v - u * v| < ((b : K) + 2) * (b : K) ^ (-(P : ℤ)) * (u * v) := by
  obtain ⟨hRS, hSuv, herr, -, -⟩ := dmul_sub_lt (P := P) hb hn hg hP hu hv
  have hS0 : 0 < dmulSum b n g u v :=
    (zpow_base_pos hb _).trans_le (dmulSum_bounds (g := g) hb hn hg hu hv).2.1
  obtain ⟨hSe1, -⟩ := expo_spec hb hS0.ne'
  rw [abs_of_pos hS0] at hSe1
  have hj : (b : K) ^ (expo b u + expo b v + 1 - 2 * n - g) ≤
      (b : K) ^ (expo b (dmulSum b n g u v) - 1 - P) := zpow_base_mono hb hcut
  have hpow1 : (b : K) ^ (expo b (dmulSum b n g u v) - P) =
      b * (b : K) ^ (expo b (dmulSum b n g u v) - 1 - P) := by
    rw [zpow_eq_mul_pred hb]
    congr 2
    ring
  have hpow2 : (b : K) ^ (expo b (dmulSum b n g u v) - 1 - P) =
      (b : K) ^ (-(P : ℤ)) * (b : K) ^ (expo b (dmulSum b n g u v) - 1) := by
    rw [← zpow_add_base hb]
    congr 1
    ring
  have h1 : ((b : K) + 2) * (b : K) ^ (-(P : ℤ)) * (b : K) ^ (expo b (dmulSum b n g u v) - 1) ≤
      ((b : K) + 2) * (b : K) ^ (-(P : ℤ)) * (u * v) :=
    mul_le_mul_of_nonneg_left (hSe1.trans hSuv)
      (mul_nonneg (by linarith [base_pos (K := K) hb]) (zpow_base_pos hb _).le)
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have h2 : ((b : K) + 2) * (b : K) ^ (-(P : ℤ)) * (b : K) ^ (expo b (dmulSum b n g u v) - 1) =
      2 * (b : K) ^ (expo b (dmulSum b n g u v) - 1 - P) +
        (b : K) ^ (expo b (dmulSum b n g u v) - P) := by
    rw [hpow1, hpow2]
    ring
  linarith

/-- Exercise 7, multiplication, the case without a scaling shift: if the sum of the partial
products is at least `b ^ (e_u + e_v - 1)`, the relative error of Program M is less than
`(b + 2) b ^ (-P)`. -/
theorem dmul_rel_err_of_le (hb : 1 < b) (hn : 2 ≤ n) (hP : P + 2 = 2 * n) {u v : K}
    (hu : 0 < u) (hv : 0 < v)
    (hS : (b : K) ^ (expo b u + expo b v - 1) ≤ dmulSum b n 0 u v) :
    |dmul b n P 0 u v - u * v| < ((b : K) + 2) * (b : K) ^ (-(P : ℤ)) * (u * v) := by
  have hS0 : 0 < dmulSum b n 0 u v := (zpow_base_pos hb _).trans_le hS
  obtain ⟨-, hSe2⟩ := expo_spec hb hS0.ne'
  rw [abs_of_pos hS0] at hSe2
  have := lt_of_zpow_base_lt hb (hS.trans_lt hSe2)
  exact dmul_rel_err_of_cut hb hn (Nat.zero_le 1) hP.le hu hv (by push_cast; omega)

/-- Exercise 8, multiplication: with the vertical line moved one place to the right, the
relative error is less than `(b + 2) b ^ (-P)` for positive operands. -/
theorem dmul_rel_err_guard_pos (hb : 1 < b) (hn : 2 ≤ n) (hP : P + 2 ≤ 2 * n) {u v : K}
    (hu : 0 < u) (hv : 0 < v) :
    |dmul b n P 1 u v - u * v| < ((b : K) + 2) * (b : K) ^ (-(P : ℤ)) * (u * v) := by
  obtain ⟨-, -, -, hlo, -⟩ := dmul_sub_lt (P := P) hb hn le_rfl hP hu hv
  exact dmul_rel_err_of_cut hb hn le_rfl hP hu hv (by push_cast; omega)

/-- Exercise 7, multiplication: the relative error of Program M is less than `3 b ^ (1 - P)`. -/
theorem dmul_rel_err (hb : 1 < b) (hn : 2 ≤ n) (hg : g ≤ 1) (hP : P + 2 ≤ 2 * n) {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    |dmul b n P g u v - u * v| < 3 * (b : K) ^ (1 - (P : ℤ)) * |u * v| := by
  rw [← abs_dmul_sub_abs, abs_mul]
  exact dmul_rel_err_pos hb hn hg hP (abs_pos.2 hu) (abs_pos.2 hv)

/-- Exercise 8, multiplication: the relative error of the improved Program M is less than
`(b + 2) b ^ (-P)`. -/
theorem dmul_rel_err_guard (hb : 1 < b) (hn : 2 ≤ n) (hP : P + 2 ≤ 2 * n) {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    |dmul b n P 1 u v - u * v| < ((b : K) + 2) * (b : K) ^ (-(P : ℤ)) * |u * v| := by
  rw [← abs_dmul_sub_abs, abs_mul]
  exact dmul_rel_err_guard_pos hb hn hP (abs_pos.2 hu) (abs_pos.2 hv)

/-- The remark after Program M: its result is never above the exact product truncated to `P`
digits, and at most two units in its last place below it. -/
theorem dmul_trunc_sub_le (hb : 1 < b) (hn : 2 ≤ n) (hg : g ≤ 1) (hP : P + 2 ≤ 2 * n)
    (hP1 : 1 ≤ P) {u v : K} (hu : 0 < u) (hv : 0 < v) :
    dmul b n P g u v ≤ truncTo b P (u * v) ∧
      truncTo b P (u * v) - dmul b n P g u v ≤ 2 * (b : K) ^ (expo b (dmul b n P g u v) - P) := by
  obtain ⟨hRS, hSuv, herr, hlo, hhi⟩ := dmul_sub_lt (P := P) hb hn hg hP hu hv
  have hS0 : 0 < dmulSum b n g u v :=
    (zpow_base_pos hb _).trans_le (dmulSum_bounds (g := g) hb hn hg hu hv).2.1
  have huv : 0 < u * v := mul_pos hu hv
  obtain ⟨-, hSe2⟩ := expo_spec hb hS0.ne'
  rw [abs_of_pos hS0] at hSe2
  have hR1 := zpow_le_truncTo (p := P) hb hP1 hS0
  have hR0 : 0 < truncTo b P (dmulSum b n g u v) := (zpow_base_pos hb _).trans_le hR1
  have heR : expo b (dmul b n P g u v) = expo b (dmulSum b n g u v) := by
    unfold dmul
    have hRS2 := truncTo_le (p := P) hb hS0.le
    exact expo_eq hb (by rwa [abs_of_pos hR0]) (by rw [abs_of_pos hR0]; linarith)
  have hmono : dmul b n P g u v ≤ truncTo b P (u * v) := truncTo_mono hb hP1 hS0.le hSuv
  refine ⟨hmono, ?_⟩
  rw [heR]
  have heT : expo b (dmulSum b n g u v) ≤ expo b (u * v) :=
    expo_le_expo hb hS0.ne' (by rw [abs_of_pos hS0, abs_of_pos huv]; exact hSuv)
  have hTm : Mult b (expo b (dmulSum b n g u v) - P) (truncTo b P (u * v)) :=
    (truncTo_mult (u * v)).mono hb (by omega)
  have hRm : Mult b (expo b (dmulSum b n g u v) - P) (dmul b n P g u v) := truncTo_mult _
  have hj : (b : K) ^ (expo b u + expo b v + 1 - 2 * n - g) ≤
      (b : K) ^ (expo b (dmulSum b n g u v) - P) := zpow_base_mono hb (by omega)
  have hT := truncTo_le (p := P) hb huv.le
  have h2 : Mult b (expo b (dmulSum b n g u v) - P)
      ((b : K) ^ (expo b (dmulSum b n g u v) - P) + (b : K) ^ (expo b (dmulSum b n g u v) - P)) :=
    (mult_zpow hb le_rfl).add (mult_zpow hb le_rfl)
  have := Mult.le_of_lt_add hb h2 (hTm.sub hRm) (by linarith)
  linarith

/-- Exercise 2: a stale value below the vertical line, added to the sum of the partial products,
does not change the result of Program M. -/
theorem dmul_garbage (hb : 1 < b) (hn : 2 ≤ n) (hg : g ≤ 1) (hP : P + 2 ≤ 2 * n) {u v γ : K}
    (hu : 0 < u) (hv : 0 < v) (hγ0 : 0 ≤ γ)
    (hγ : γ < (b : K) ^ (expo b u + expo b v + 1 - 2 * n - g)) :
    truncTo b P (dmulSum b n g u v + γ) = dmul b n P g u v := by
  obtain ⟨-, -, -, hlo, -⟩ := dmul_sub_lt (P := P) hb hn hg hP hu hv
  obtain ⟨hSm, hS1, -, -⟩ := dmulSum_bounds (g := g) hb hn hg hu hv
  have hS0 : 0 < dmulSum b n g u v := (zpow_base_pos hb _).trans_le hS1
  obtain ⟨hSe1, hSe2⟩ := expo_spec hb hS0.ne'
  rw [abs_of_pos hS0] at hSe1 hSe2
  have h1 := Mult.le_sub_of_lt hb (mult_zpow hb (by omega)) hSm hSe2
  have hSγ : 0 < dmulSum b n g u v + γ := by linarith
  have he : expo b (dmulSum b n g u v + γ) = expo b (dmulSum b n g u v) :=
    expo_eq hb (by rw [abs_of_pos hSγ]; linarith) (by rw [abs_of_pos hSγ]; linarith)
  unfold dmul truncTo
  rw [he]
  exact truncMult_add_small hb (by omega) hS0.le hSm hγ0 hγ

/-! ### The division method of the text -/

/-- The method that follows Eq. (2), on fractions with `n`-digit words: the quotient `w` of `u`
by the leading word `v_m` of `v` is truncated to `2 n` places, and the correction
`w_m v_l / v_m`, also truncated to `2 n` places, is subtracted from it. -/
def ddivText (b n : ℕ) (u v : K) : K :=
  truncMult b (-(2 * n : ℤ)) (u / truncMult b (-(n : ℤ)) v) -
    truncMult b (-(2 * n : ℤ))
      (truncMult b (-(n : ℤ)) (truncMult b (-(2 * n : ℤ)) (u / truncMult b (-(n : ℤ)) v)) *
        (v - truncMult b (-(n : ℤ)) v) / truncMult b (-(n : ℤ)) v)

end Field

/-! ### Decimal examples -/

/-- The worst case of Program A, in eight-digit decimal arithmetic: `1 + (-0.99999999)` gives
`10 ^ (-7)` instead of `10 ^ (-8)`, a relative error of exactly `b - 1 = 9`; one guard digit
gives the exact sum. -/
theorem dadd_worst_case :
    dadd 10 8 0 (1 : ℚ) (-99999999 / 10 ^ 8) = 1 / 10 ^ 7 ∧
      dadd 10 8 1 (1 : ℚ) (-99999999 / 10 ^ 8) = 1 / 10 ^ 8 := by
  decide +kernel

/-- Program M two units low, in decimal with eight-digit operands split into five-digit words:
for `u = 0.31333204` and `v = 0.23802165`, the exact product truncated to eight digits is
`0.074579809`, Program M gives `0.074579807`, and the improved version gives `0.074579809`. -/
theorem dmul_two_units :
    truncTo 10 8 ((31333204 / 10 ^ 8 : ℚ) * (23802165 / 10 ^ 8)) = 74579809 / 10 ^ 9 ∧
      dmul 10 5 8 0 (31333204 / 10 ^ 8 : ℚ) (23802165 / 10 ^ 8) = 74579807 / 10 ^ 9 ∧
      dmul 10 5 8 1 (31333204 / 10 ^ 8 : ℚ) (23802165 / 10 ^ 8) = 74579809 / 10 ^ 9 := by
  decide +kernel

end TAOCP.S4_2_3
