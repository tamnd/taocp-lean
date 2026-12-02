/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V2.S4_5_3

/-!
# Exercise 4.5.3-32 [20]

A Morse code sequence of width `n` is a word of dots (width `1`) and dashes (width `2`) with total width `n`. Part (a): the continuant `K_n(x_1, ..., x_n)` is the sum, over the Morse code sequences of width `n`, of the product of the `x_j` at the positions `j` that a dot occupies. Part (b), Euler's rule: `K_{m+n}(x_1, ..., x_{m+n}) = K_m(x_1, ..., x_m) K_n(x_{m+1}, ..., x_{m+n}) + K_{m-1}(x_1, ..., x_{m-1}) K_{n-1}(x_{m+2}, ..., x_{m+n})`. The continuant is `TAOCP.S4_5_3.cont`, the words are `TAOCP.S4_5_3.morse` and the weight of a word is `TAOCP.S4_5_3.morseWeight`. In (b) the two lists are nonempty, so `m, n ≥ 1`.

Kind: K1.
-/

namespace TAOCP.S4_5_3.Ex32

/-- Part (a). -/
def statementA : Prop :=
  ∀ xs : List ℤ, cont xs = ∑ w ∈ morse xs.length, morseWeight xs w

/-- Part (b). The lists `xs` and `ys` are `x_1, ..., x_m` and `x_{m+1}, ..., x_{m+n}`. -/
def statementB : Prop :=
  ∀ xs ys : List ℤ, xs ≠ [] → ys ≠ [] →
    cont (xs ++ ys) = cont xs * cont ys + cont xs.dropLast * cont ys.tail

def statement : Prop := statementA ∧ statementB

end TAOCP.S4_5_3.Ex32
