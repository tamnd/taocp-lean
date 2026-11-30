/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.4-29 [M22]

A function `f` of the positive integers is multiplicative when `f (r s) = f r f s` for relatively prime `r` and `s`. Show that these are multiplicative: (a) `n^c` for a real constant `c`; (b) the bracket `[n is not divisible by k² for any integer k > 1]`; (c) `c^k`, where `k` is the number of distinct primes that divide `n`; (d) the product of two multiplicative functions.

Kind: K1.
-/

namespace TAOCP.S1_2_4.Ex29

/-- `f` is multiplicative: `f (r s) = f r f s` for relatively prime positive `r` and `s`. -/
def IsMultiplicative (f : ℕ → ℝ) : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Nat.Coprime r s → f (r * s) = f r * f s

open Classical in
/-- The bracket of part (b). -/
noncomputable def squareFree (n : ℕ) : ℝ := if ∀ k : ℕ, 1 < k → ¬ k ^ 2 ∣ n then 1 else 0

def statement : Prop :=
  (∀ c : ℝ, IsMultiplicative fun n => (n : ℝ) ^ c) ∧
    IsMultiplicative squareFree ∧
    (∀ c : ℝ, IsMultiplicative fun n => c ^ n.primeFactors.card) ∧
    (∀ f g : ℕ → ℝ, IsMultiplicative f → IsMultiplicative g → IsMultiplicative fun n => f n * g n)

end TAOCP.S1_2_4.Ex29
