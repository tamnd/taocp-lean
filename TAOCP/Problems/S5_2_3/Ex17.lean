/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S5_2_3

/-!
# Exercise 5.2.3-17 [20]

A heap can be created by inserting the keys one at a time with the algorithm of exercise 16, or by the heap creation phase of Algorithm H. Do the two methods create the same heap from the same input? The answer is no. The input is a list of naturals, put in the places `1` to `n`. The statement says that the two arrays agree on the places `1` to `n` for every input.

Kind: K2.
-/

namespace TAOCP.S5_2_3.Ex17

def answer : Bool := false

def statement : Prop :=
  (∀ l : List ℕ,
    TAOCP.S5_2_3.toList (TAOCP.S5_2_3.heapify (TAOCP.S5_2_3.ofList 0 l) l.length).1 l.length =
      TAOCP.S5_2_3.toList (TAOCP.S5_2_3.buildByInsertion 0 l) l.length) ↔ answer = true

end TAOCP.S5_2_3.Ex17
