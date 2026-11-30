/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.6-3 [00]

How many bridge hands are possible, that is, how many ways are there to choose 13 cards from a deck of 52?

Kind: K3.
-/

namespace TAOCP.S1_2_6.Ex3

def answer : ℕ := 635013559600

def statement : Prop :=
  Nat.choose 52 13 = answer

end TAOCP.S1_2_6.Ex3
