/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-4 [13]

Given that the common logarithm of `1000!` is `2567.60464...`, find how many decimal digits `1000!` has, its most significant digit and its least significant digit. The statement is about `1000!` itself, in base 10, and does not use the given logarithm.

(a) The number of digits.
(b) The most significant digit.
(c) The least significant digit.

Kind: K3 for each part.
-/

namespace TAOCP.S1_2_5.Ex4

namespace a

def answer : ℕ := 2568

def statement : Prop :=
  (Nat.digits 10 (Nat.factorial 1000)).length = answer

end a

namespace b

def answer : ℕ := 4

def statement : Prop :=
  (Nat.digits 10 (Nat.factorial 1000)).getLast? = some answer

end b

namespace c

def answer : ℕ := 0

def statement : Prop :=
  Nat.factorial 1000 % 10 = answer

end c

end TAOCP.S1_2_5.Ex4
