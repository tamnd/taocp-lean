/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_1_2

/-!
# Exercise 5.1.2-23 [M23]

A strand of DNA is a word on four letters. Copy a strand, break the copy into single letters, and recombine the letters at random. Show that the number of places where the new strand differs from the original is more likely to be even than odd. The statement says that, among the words `u` that have the same letter counts as `w`, those that differ from `w` in an odd number of places are no more numerous than those that differ in an even number. The statement has any number `m` of letters.

Kind: K3.
-/

namespace TAOCP.S5_1_2.Ex23

open TAOCP.S5_1_2 Finset

def statement : Prop :=
  ∀ (n m : ℕ) (w : Fin n → Fin m),
    #(univ.filter fun u : Fin n → Fin m =>
        (∀ j, content u j = content w j) ∧ Odd #(univ.filter fun i => u i ≠ w i)) ≤
      #(univ.filter fun u : Fin n → Fin m =>
        (∀ j, content u j = content w j) ∧ Even #(univ.filter fun i => u i ≠ w i))

end TAOCP.S5_1_2.Ex23
