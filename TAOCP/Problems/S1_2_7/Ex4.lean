/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-4 [10]

Decide which of these hold for all positive integers `n`: (a) `H_n < ln n`; (b) `H_n > ln n`; (c) `H_n > ln n + γ`. Each statement says that the claim holds for all `n ≥ 1` if and only if the answer is `true`.

(a) `H_n < ln n`.
(b) `H_n > ln n`.
(c) `H_n > ln n + γ`.

Kind: K2 for each part.
-/

namespace TAOCP.S1_2_7.Ex4

namespace a

def answer : Bool := false

def statement : Prop :=
  (∀ n : ℕ, 0 < n → ((harmonic n : ℚ) : ℝ) < Real.log n) ↔ answer = true

end a

namespace b

def answer : Bool := true

def statement : Prop :=
  (∀ n : ℕ, 0 < n → Real.log n < ((harmonic n : ℚ) : ℝ)) ↔ answer = true

end b

namespace c

def answer : Bool := true

def statement : Prop :=
  (∀ n : ℕ, 0 < n → Real.log n + Real.eulerMascheroniConstant < ((harmonic n : ℚ) : ℝ)) ↔ answer = true

end c

end TAOCP.S1_2_7.Ex4
