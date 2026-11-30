/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.Notation.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Falling and rising factorial powers

The book writes `x^{\underline k}` for the falling power `x (x-1) ... (x-k+1)` and `x^{\overline k}` for the rising power `x (x+1) ... (x+k-1)` (Section 1.2.5, Eqs. (18) and (19)). This file defines them as `TAOCP.fallingPow` and `TAOCP.risingPow`, the values of `descPochhammer` and `ascPochhammer`. The bridges are `Nat.descFactorial` and `Nat.ascFactorial` for natural `x`.

For a negative exponent the book uses the Gamma function (Section 1.2.5, Eq. (21)). This file gives these values their own definitions, `fallingPowInt` and `risingPowInt`, with an exponent in `ℤ`. The Gamma form for the rising power is `risingPow_eq_Gamma_div`.
-/

open Polynomial

namespace TAOCP

section Semiring

variable {S : Type*} [Semiring S]

/-- The rising power `x (x+1) ... (x+k-1)`. -/
noncomputable def risingPow (x : S) (k : ℕ) : S := (ascPochhammer S k).eval x

@[simp]
theorem risingPow_zero (x : S) : risingPow x 0 = 1 := by
  simp [risingPow]

theorem risingPow_succ (x : S) (k : ℕ) : risingPow x (k + 1) = risingPow x k * (x + k) :=
  ascPochhammer_succ_eval k x

/-- The bridge to `Nat.ascFactorial`. -/
theorem risingPow_natCast (n k : ℕ) : risingPow (n : S) k = (n.ascFactorial k : S) := by
  rw [risingPow, ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial]

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- The falling power `x (x-1) ... (x-k+1)`. -/
noncomputable def fallingPow (x : R) (k : ℕ) : R := (descPochhammer R k).eval x

@[simp]
theorem fallingPow_zero (x : R) : fallingPow x 0 = 1 := by
  simp [fallingPow]

theorem fallingPow_succ (x : R) (k : ℕ) : fallingPow x (k + 1) = fallingPow x k * (x - k) :=
  descPochhammer_succ_eval k x

/-- The bridge to `Nat.descFactorial`. -/
theorem fallingPow_natCast (n k : ℕ) : fallingPow (n : R) k = (n.descFactorial k : R) := by
  rw [fallingPow, descPochhammer_eval_eq_descFactorial]

/-- A falling power is a rising power that starts at its last factor. -/
theorem fallingPow_eq_risingPow (x : R) (k : ℕ) : fallingPow x k = risingPow (x - k + 1) k := by
  rw [fallingPow, risingPow, descPochhammer_eval_eq_ascPochhammer]

/-- The book's Eq. 1.2.5-(20) read from right to left: a rising power at `-x` is a signed falling power at `x`. -/
theorem risingPow_neg (x : R) (k : ℕ) : risingPow (-x) k = (-1) ^ k * fallingPow x k := by
  rw [risingPow, fallingPow, ascPochhammer_eval_neg_eq_descPochhammer]

end Ring

section Field

variable {K : Type*} [Field K]

/-- The binomial coefficient is a falling power over a factorial (Section 1.2.6, Eq. (3)). -/
theorem binom_eq_fallingPow_div (r : K) (k : ℕ) : binom r k = fallingPow r k / (k.factorial : K) :=
  rfl

/-- The falling power with an exponent in `ℤ`. For `k = -m` it is `1 / ((x+1) (x+2) ... (x+m))`. -/
noncomputable def fallingPowInt (x : K) : ℤ → K
  | .ofNat k => fallingPow x k
  | .negSucc m => (risingPow (x + 1) (m + 1))⁻¹

/-- The rising power with an exponent in `ℤ`. For `k = -m` it is `1 / ((x-1) (x-2) ... (x-m))`. -/
noncomputable def risingPowInt (x : K) : ℤ → K
  | .ofNat k => risingPow x k
  | .negSucc m => (fallingPow (x - 1) (m + 1))⁻¹

theorem fallingPowInt_natCast (x : K) (k : ℕ) : fallingPowInt x k = fallingPow x k := rfl

theorem risingPowInt_natCast (x : K) (k : ℕ) : risingPowInt x k = risingPow x k := rfl

theorem fallingPowInt_neg (x : K) : ∀ m : ℕ, fallingPowInt x (-(m : ℤ)) = (risingPow (x + 1) m)⁻¹
  | 0 => by
    show fallingPow x 0 = (risingPow (x + 1) 0)⁻¹
    simp
  | m + 1 => rfl

theorem risingPowInt_neg (x : K) : ∀ m : ℕ, risingPowInt x (-(m : ℤ)) = (fallingPow (x - 1) m)⁻¹
  | 0 => by
    show risingPow x 0 = (fallingPow (x - 1) 0)⁻¹
    simp
  | m + 1 => rfl

end Field

section Gamma

/-- The rising power as a quotient of Gamma values, first in product form. The point `x` is not a pole of the Gamma function. -/
theorem Gamma_add_natCast (x : ℝ) (hx : ∀ m : ℕ, x ≠ -m) (k : ℕ) :
    Real.Gamma (x + k) = risingPow x k * Real.Gamma x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : x + k ≠ 0 := fun h => hx k (by linarith)
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hk, ih, risingPow_succ]
    ring

/-- The Gamma form of the rising power (Section 1.2.5, Eq. (21)). -/
theorem risingPow_eq_Gamma_div (x : ℝ) (hx : ∀ m : ℕ, x ≠ -m) (k : ℕ) :
    risingPow x k = Real.Gamma (x + k) / Real.Gamma x := by
  rw [Gamma_add_natCast x hx k, mul_div_cancel_right₀ _ (Real.Gamma_ne_zero hx)]

end Gamma

end TAOCP
