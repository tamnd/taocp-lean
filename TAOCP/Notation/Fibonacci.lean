/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Group.Basic

/-!
# Fibonacci numbers

The book writes `F_n` for the Fibonacci numbers, with `F_0 = 0`, `F_1 = 1` and `F_{n+2} = F_{n+1} + F_n` (Section 1.2.8). For a natural `n` this is `Nat.fib n` of Mathlib. The book also uses negative indices, with `F_{-n} = (-1)^(n+1) F_n` (Section 1.2.8). This file defines `TAOCP.fibInt` on the integers.
-/

namespace TAOCP

/-- Knuth's `F_n` for an integer `n`. For `n = -(m+1)` the value is `(-1)^m F_{m+1}`, which is `(-1)^(n+1) F_n` with `n = m+1`. -/
def fibInt : ℤ → ℤ
  | .ofNat n => Nat.fib n
  | .negSucc m => (-1) ^ m * Nat.fib (m + 1)

@[simp]
theorem fibInt_natCast (n : ℕ) : fibInt n = Nat.fib n := rfl

theorem fibInt_neg_natCast (n : ℕ) : fibInt (-(n : ℤ)) = (-1) ^ (n + 1) * Nat.fib n := by
  cases n with
  | zero => simp [fibInt]
  | succ m =>
    show fibInt (Int.negSucc m) = _
    simp [fibInt, pow_succ]

end TAOCP
