/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.1-9 [15]

Convert the octal numbers `12`, `5655`, `2550276`, `76545336` and `3726755` to hexadecimal.

The answers are `A`, `BAD`, `AD0BE`, `FACADE` and `FADED`. Digit lists are written here with the
most significant digit first, as on paper, so `Nat.ofDigits` is applied to the reversed list; the
hexadecimal letters `A, ..., F` are the digits `10, ..., 15`. The statement says that each octal
number and its hexadecimal answer have the same value, and that the answer has digits below `16`
and no leading zero, so it is the hexadecimal representation.

Kind: K1.
-/

namespace TAOCP.S4_1.Ex9

/-- The octal numbers of the exercise, most significant digit first. -/
def octal : List (List ℕ) :=
  [[1, 2], [5, 6, 5, 5], [2, 5, 5, 0, 2, 7, 6], [7, 6, 5, 4, 5, 3, 3, 6], [3, 7, 2, 6, 7, 5, 5]]

/-- The answers `A`, `BAD`, `AD0BE`, `FACADE`, `FADED`, most significant digit first. -/
def hex : List (List ℕ) :=
  [[10], [11, 10, 13], [10, 13, 0, 11, 14], [15, 10, 12, 10, 13, 14], [15, 10, 13, 14, 13]]

def statement : Prop :=
  octal.length = hex.length ∧
    ∀ p ∈ octal.zip hex, Nat.ofDigits 8 p.1.reverse = Nat.ofDigits 16 p.2.reverse ∧
      (∀ d ∈ p.2, d < 16) ∧ p.2.head? ≠ some 0

end TAOCP.S4_1.Ex9
