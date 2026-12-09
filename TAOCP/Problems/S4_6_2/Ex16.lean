/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.2-16 [M30]

Finite fields. Let `p` be prime.

(a) If `f` is irreducible modulo `p` of degree `n`, the `p ^ n` polynomials of degree below `n`
form a field under arithmetic modulo `f` and `p`. Here this field is the quotient ring
`(ZMod p)[x] / (f)`, whose elements are the residues of those polynomials: it is a field and it
has `p ^ n` elements.

(b) Every field with `p ^ n` elements has a primitive element `ξ`: its nonzero elements are
`1, ξ, ξ ^ 2, ..., ξ ^ (p ^ n - 2)`.

(c) If `f` is irreducible modulo `p` of degree `n`, then `f` divides `x ^ (p ^ m) - x` exactly
when `n` divides `m`. As a consequence, a polynomial `f` of degree `n ≥ 1` is irreducible modulo
`p` exactly when `f` divides `x ^ (p ^ n) - x` and `f` is prime to `x ^ (p ^ (n / q)) - x` for
every prime `q` dividing `n`.

Kind: K1.
-/

namespace TAOCP.S4_6_2.Ex16

open Polynomial

def statement : Prop :=
  -- (a)
  (∀ p : ℕ, p.Prime → ∀ f : (ZMod p)[X], Irreducible f →
    IsField ((ZMod p)[X] ⧸ Ideal.span {f}) ∧
      Nat.card ((ZMod p)[X] ⧸ Ideal.span {f}) = p ^ f.natDegree) ∧
  -- (b); `p ^ n - 1` does not truncate since `p ^ n ≥ 1`
  (∀ (F : Type) [Field F] [Fintype F] (p n : ℕ), p.Prime → Fintype.card F = p ^ n →
    ∃ ξ : F, ∀ x : F, x ≠ 0 → ∃ k < p ^ n - 1, ξ ^ k = x) ∧
  -- (c)
  (∀ p : ℕ, p.Prime → ∀ f : (ZMod p)[X], Irreducible f → ∀ m : ℕ,
    f ∣ X ^ p ^ m - X ↔ f.natDegree ∣ m) ∧
  -- the consequence of (c); `n / q` is exact since `q ∣ n`
  (∀ p : ℕ, p.Prime → ∀ f : (ZMod p)[X], 0 < f.natDegree →
    (Irreducible f ↔ f ∣ X ^ p ^ f.natDegree - X ∧
      ∀ q : ℕ, q.Prime → q ∣ f.natDegree → IsCoprime f (X ^ p ^ (f.natDegree / q) - X)))

end TAOCP.S4_6_2.Ex16
