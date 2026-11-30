/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-25 [M20]

Do the factorial powers satisfy a law like `x^(m+n) = x^m x^n`? The statement gives the answer for natural exponents: the plain law fails, and the laws with a shift hold, `x^(m+n falling) = x^(m falling) (x - m)^(n falling)` and `x^(m+n rising) = x^(m rising) (x + m)^(n rising)`. Part (c) is a counterexample to the plain law for the falling powers. The exponents are natural numbers, as in Eqs. (18) and (19).

(a) The law with a shift for falling powers.
(b) The law with a shift for rising powers.
(c) The plain law fails for falling powers.

Kind: K1 for each part.
-/

namespace TAOCP.S1_2_5.Ex25

namespace a

def statement : Prop :=
  ∀ (x : ℝ) (m n : ℕ), fallingPow x (m + n) = fallingPow x m * fallingPow (x - m) n

end a

namespace b

def statement : Prop :=
  ∀ (x : ℝ) (m n : ℕ), risingPow x (m + n) = risingPow x m * risingPow (x + m) n

end b

namespace c

def statement : Prop :=
  ¬ ∀ (x : ℝ) (m n : ℕ), fallingPow x (m + n) = fallingPow x m * fallingPow x n

end c

end TAOCP.S1_2_5.Ex25
