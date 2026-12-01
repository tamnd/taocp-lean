/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.9-24 [M22]

Prove that for every generating function `G(z)`, `∑_k C(m, k) [z^(n-k)] G(z)^k = [z^n] (1 + z G(z))^m`. Evaluate both sides for (a) `G(z) = 1 / (1 - z)` and (b) `G(z) = (e^z - 1) / z`. This is about formal power series. The sum is over the pairs `(k, n - k)`. The common value is `C(m + n - 1, n)` for (a), as `Nat.multichoose m n`, and `m^n / n!` for (b).

Kind: K3.
-/

open PowerSeries

namespace TAOCP.S1_2_9.Ex24

/-- The left side of the identity. -/
noncomputable def lhs (G : ℚ⟦X⟧) (m n : ℕ) : ℚ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (m.choose p.1 : ℚ) * coeff p.2 (G ^ p.1)

def answerA (m n : ℕ) : ℚ := (Nat.multichoose m n : ℚ)

noncomputable def answerB (m n : ℕ) : ℚ := (m : ℚ) ^ n / n.factorial

def statement : Prop :=
  (∀ (G : ℚ⟦X⟧) (m n : ℕ), lhs G m n = coeff n ((1 + X * G) ^ m)) ∧
    (∀ m n : ℕ, lhs (ogf fun _ : ℕ => (1 : ℚ)) m n = answerA m n) ∧
    (∀ m n : ℕ, lhs (ogf fun k : ℕ => 1 / ((k + 1).factorial : ℚ)) m n = answerB m n)

end TAOCP.S1_2_9.Ex24
