/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 4.6.2-2 [M25]

(a) Over a unique factorization domain, every monic polynomial `u` has exactly one expression
`u = v ^ 2 w` in which `v` and `w` are monic and `w` is squarefree, meaning that no `d ^ 2` with
`deg d > 0` divides `w`. (b) Count the monic squarefree polynomials of degree `n` modulo a prime
`p`.

The answer to (b) is `1` for `n = 0`, `p` for `n = 1` and `p ^ n - p ^ (n - 1)` for `n ≥ 2`.
Over a field, squarefree in the sense of (a) is Mathlib's `Squarefree`.

Kind: K1.
-/

namespace TAOCP.S4_6_2.Ex2

open Polynomial

def statement : Prop :=
  -- (a)
  (∀ (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (u : R[X]), u.Monic →
    ∃! vw : R[X] × R[X], vw.1.Monic ∧ vw.2.Monic ∧
      (∀ d : R[X], 0 < d.natDegree → ¬ d ^ 2 ∣ vw.2) ∧ u = vw.1 ^ 2 * vw.2) ∧
  -- (b); for `n ≥ 2`, `n - 1` does not truncate and `p ^ (n - 1) ≤ p ^ n`
  (∀ p n : ℕ, p.Prime →
    Nat.card {u : (ZMod p)[X] // u.Monic ∧ u.natDegree = n ∧ Squarefree u} =
      if n < 2 then p ^ n else p ^ n - p ^ (n - 1))

end TAOCP.S4_6_2.Ex2
