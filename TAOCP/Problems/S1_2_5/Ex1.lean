/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-1 [00]

How many ways are there to shuffle a deck of 52 cards? A shuffle is a permutation of the 52 cards.

Kind: K3.
-/

namespace TAOCP.S1_2_5.Ex1

def answer : ℕ := Nat.factorial 52

def statement : Prop :=
  Fintype.card (Equiv.Perm (Fin 52)) = answer

end TAOCP.S1_2_5.Ex1
