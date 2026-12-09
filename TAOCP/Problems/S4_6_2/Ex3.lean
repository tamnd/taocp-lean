/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.2-3 [M25]

The Chinese remainder theorem for polynomials. Take nonzero polynomials `u_1, ..., u_r` over a
field `S`, any two of them relatively prime (no common divisor except units), and arbitrary
polynomials `w_1, ..., w_r`. Show that exactly one polynomial `v` has degree below
`deg u_1 + ... + deg u_r` and satisfies `v ≡ w_j (mod u_j)` for every `j`. Then decide whether
the same holds over the integers.

The statement is the theorem over every field together with the answer to the question: over
`ℤ` it fails (for `u_1 = x` and `u_2 = x - 2` there is no `v` at all).

Kind: K1.
-/

namespace TAOCP.S4_6_2.Ex3

open Polynomial

/-- The Chinese remainder property for polynomials over the ring `S`. -/
def CRT (S : Type) [CommRing S] : Prop :=
  ∀ (r : ℕ) (u w : Fin r → S[X]), (∀ j, u j ≠ 0) → Pairwise (fun j k => IsRelPrime (u j) (u k)) →
    ∃! v : S[X], v.degree < ((∑ j, (u j).natDegree : ℕ) : WithBot ℕ) ∧ ∀ j, u j ∣ v - w j

def statement : Prop :=
  (∀ (S : Type) [Field S], CRT S) ∧ ¬ CRT ℤ

end TAOCP.S4_6_2.Ex3
