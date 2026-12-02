/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.5.3-28 [M23]

Prove the identities of `φ`, `μ` and `Λ`, the totient, the Möbius function and the von Mangoldt function, for every `n ≥ 1`. (a) `∑ μ(d) = [n = 1]` over the divisors `d` of `n`. (b) `ln n = ∑ Λ(d)` and `n = ∑ φ(d)` over the divisors. (c) `Λ(n) = ∑ μ(n / d) ln d` and `φ(n) = ∑ μ(n / d) d` over the divisors. In (c) the quotient `n / d` is exact, because `d` divides `n`.

Kind: K1.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TAOCP.S4_5_3.Ex28

/-- Part (a). -/
def statementA : Prop :=
  ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0

/-- Part (b). -/
def statementB : Prop :=
  ∀ n : ℕ, 0 < n →
    Real.log n = ∑ d ∈ n.divisors, Λ d ∧ n = ∑ d ∈ n.divisors, Nat.totient d

/-- Part (c). -/
def statementC : Prop :=
  ∀ n : ℕ, 0 < n →
    Λ n = ∑ d ∈ n.divisors, (μ (n / d) : ℝ) * Real.log d ∧
    (Nat.totient n : ℤ) = ∑ d ∈ n.divisors, (μ (n / d) : ℤ) * d

def statement : Prop := statementA ∧ statementB ∧ statementC

end TAOCP.S4_5_3.Ex28
