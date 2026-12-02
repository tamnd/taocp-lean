/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_1

/-!
# Exercise 6.2.1-28 [M23]

The Thue trees are the expressions `T₀(x) = x ∗ x`, `T₁(x) = x` and `T_{n+2}(x) = T_{n+1}(x) ∗ T_n(x)` in a binary operation `∗`. (a) How many times does `x` occur in `T_n(x)`, in terms of Fibonacci numbers? (b) If `(x ∗ (x ∗ x)) ∗ (x ∗ (x ∗ x)) = x` holds for all `x`, show that `T_m(T_n(x)) = T_{m+n-1}(x)` for `m ≥ 0` and `n ≥ 1`. The statement says, for (a), that `T₀` has `2` leaves and `T_{n+1}` has `F_{n+2} + F_n` leaves, which is `F_{n'+1} + F_{n'-1}` for `n' = n + 1`, and, for (b), that `T_m(T_{n+1}(x)) = T_{m+n}(x)`. The index of (b) is shifted by one so that no natural subtraction occurs.

Kind: K3 for each part.
-/

namespace TAOCP.S6_2_1.Ex28

def statement : Prop :=
  (∀ n : ℕ, (thue 0).leaves = 2 ∧ (thue (n + 1)).leaves = Nat.fib (n + 2) + Nat.fib n) ∧
    ∀ (M : Type) (op : M → M → M), (∀ x, op (op x (op x x)) (op x (op x x)) = x) →
      ∀ (m n : ℕ) (x : M), thueFn op m (thueFn op (n + 1) x) = thueFn op (m + n) x

end TAOCP.S6_2_1.Ex28
