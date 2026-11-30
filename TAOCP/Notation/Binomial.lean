/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Binomial

/-!
# Binomial coefficients with a general upper index

The book defines `binom r k` for every real or complex `r` and every integer `k` (Section 1.2.6, Eq. (3)). For `k ≥ 0` it is `r (r-1) ... (r-k+1) / k!`, and for `k < 0` it is zero. `Nat.choose` covers only natural `r` and uses truncated subtraction, so the identities of Section 1.2.6 are stated with `TAOCP.binom` instead.

The falling product `r (r-1) ... (r-k+1)` is the value of `descPochhammer` at `r`. There are two bridges to Mathlib: `binom_natCast` to `Nat.choose` for natural `r`, and `binom_eq_ringChoose` to `Ring.choose` for `r` in a field of characteristic zero.
-/

open Polynomial

namespace TAOCP

variable {R : Type*} [Field R]

/-- Knuth's binomial coefficient of Section 1.2.6, Eq. (3), for an element `r` of a field and an integer `k`. It is zero for `k < 0`. -/
noncomputable def binom (r : R) : ℤ → R
  | .ofNat k => (descPochhammer R k).eval r / (k.factorial : R)
  | .negSucc _ => 0

theorem binom_natCast_right (r : R) (k : ℕ) :
    binom r k = (descPochhammer R k).eval r / (k.factorial : R) := rfl

theorem binom_of_neg (r : R) {k : ℤ} (hk : k < 0) : binom r k = 0 := by
  cases k with
  | ofNat k => exact absurd (show ((k : ℕ) : ℤ) < 0 from hk) (by omega)
  | negSucc _ => rfl

@[simp]
theorem binom_zero_right (r : R) : binom r 0 = 1 := by
  show binom r ((0 : ℕ) : ℤ) = 1
  rw [binom_natCast_right]
  simp

/-- The bridge to `Nat.choose`: for natural `n` and `k`, `binom n k` is `n.choose k`. -/
theorem binom_natCast [CharZero R] (n k : ℕ) : binom (n : R) k = (n.choose k : R) := by
  rw [binom_natCast_right, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- The bridge to `Ring.choose`: in a field of characteristic zero, `binom r k` is `Ring.choose r k` for natural `k`. -/
theorem binom_eq_ringChoose [CharZero R] (r : R) (k : ℕ) : binom r k = Ring.choose r k := by
  rw [Ring.choose_eq_smul, binom_natCast_right, smul_eq_mul, ← aeval_eq_smeval, aeval_def,
    ← eval_map, descPochhammer_map, div_eq_inv_mul]

end TAOCP
