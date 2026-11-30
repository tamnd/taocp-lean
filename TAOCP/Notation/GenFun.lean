/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Generating functions

The book uses formal power series as generating functions (Section 1.2.9). The ordinary generating function of `a` is `∑ a_n z^n` and the exponential generating function is `∑ a_n z^n / n!`. This file defines them as `TAOCP.ogf` and `TAOCP.egf` in `PowerSeries`. A statement about convergence for a real or complex `z` uses the analytic sum instead.
-/

open PowerSeries

namespace TAOCP

variable {R : Type*} [CommRing R]

/-- The ordinary generating function of a sequence. -/
def ogf (a : ℕ → R) : PowerSeries R := PowerSeries.mk a

/-- The exponential generating function of a sequence. -/
def egf [Algebra ℚ R] (a : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => algebraMap ℚ R (1 / n.factorial) * a n

@[simp]
theorem coeff_ogf (a : ℕ → R) (n : ℕ) : coeff n (ogf a) = a n := coeff_mk n a

@[simp]
theorem coeff_egf [Algebra ℚ R] (a : ℕ → R) (n : ℕ) :
    coeff n (egf a) = algebraMap ℚ R (1 / n.factorial) * a n :=
  coeff_mk n _

/-- The product of two ordinary generating functions is the generating function of the convolution. -/
theorem coeff_ogf_mul (a b : ℕ → R) (n : ℕ) :
    coeff n (ogf a * ogf b) = ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 := by
  simp only [coeff_mul, coeff_ogf]

/-- The exponential generating function of the constant sequence 1 is `exp`. -/
theorem egf_one [Algebra ℚ R] : egf (fun _ => (1 : R)) = exp R := by
  ext n
  simp [coeff_exp]

end TAOCP
