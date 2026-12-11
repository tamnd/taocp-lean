/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_2_3

/-!
# Exercise 4.2.3-2 [20]

Program M does not clear register X before the partial products are added, so a stale byte
of X can enter the sum below the vertical line of Fig. 4. Would clearing X make the result
more accurate? It would not: for eight-digit operands in base `b`, split into five-digit words,
any nonnegative amount less than one unit of the cut, added to the sum of the partial products,
leaves the normalized and truncated result unchanged. The operands are taken positive, as the
program works with magnitudes.

Kind: K2.
-/

namespace TAOCP.S4_2_3.Ex2

open TAOCP.S4_2_1

def statement : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ u v γ : ℚ, 0 < u → 0 < v → 0 ≤ γ →
    γ < (b : ℚ) ^ (expo b u + expo b v - 9) →
      truncTo b 8 (dmulSum b 5 0 u v + γ) = dmul b 5 8 0 u v

end TAOCP.S4_2_3.Ex2
