/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.Algorithm.CompMethod
import Mathlib.Data.Int.Init

/-!
# Section 1.2.1: Algorithm E, the extended form

Section 1.2.1 extends Euclid's algorithm. For positive integers `m` and `n` it finds `d = gcd(m, n)` and integers `a` and `b` with `am + bn = d`. The variables are `a'`, `a`, `b'`, `b`, `c`, `d`, `q` and `r`. The steps are:

* E1 (start): `a' ← 1`, `b ← 1`, `a ← 0`, `b' ← 0`, `c ← m`, `d ← n`;
* E2 (divide): `q` and `r` get the quotient and the remainder of `c` divided by `d`;
* E3 (test): if `r = 0`, stop; then `am + bn = d`;
* E4 (next): `c ← d`, `d ← r`, and the pairs `(a', a)` and `(b', b)` become `(a, a' - qa)` and `(b, b' - qb)`; go back to E2.

The book proves the algorithm with the assertions of its Fig. 4. Eqs. (6) are the two equations `a'm + b'n = c` and `am + bn = d`. This file writes the algorithm in step format, with the label `done` for the output states.
-/

namespace TAOCP.S1_2_1

/-- The step labels of the extended Algorithm E, and `done` for the output states. -/
inductive Label
  | E1
  | E2
  | E3
  | E4
  | done
  deriving DecidableEq, Repr

/-- The variables of the extended Algorithm E. The inputs `m`, `n` and the values `c`, `d`, `q`, `r` are natural numbers. The coefficients can be negative, so they are integers. -/
structure Store where
  m : ℕ
  n : ℕ
  a' : ℤ
  a : ℤ
  b' : ℤ
  b : ℤ
  c : ℕ
  d : ℕ
  q : ℕ
  r : ℕ
  deriving DecidableEq, Repr

/-- The step E4 on the store. -/
def Store.e4 (s : Store) : Store :=
  { s with c := s.d, d := s.r, a' := s.a, a := s.a' - s.q * s.a, b' := s.b, b := s.b' - s.q * s.b }

/-- One step of the extended Algorithm E. -/
def step : Label × Store → Label × Store
  | (.E1, s) => (.E2, { s with a' := 1, b := 1, a := 0, b' := 0, c := s.m, d := s.n })
  | (.E2, s) => (.E3, { s with q := s.c / s.d, r := s.c % s.d })
  | (.E3, s) => if s.r = 0 then (.done, s) else (.E4, s)
  | (.E4, s) => (.E2, s.e4)
  | (.done, s) => (.done, s)

/-- The input state for `m` and `n`. The other variables start at zero. -/
def start (m n : ℕ) : Label × Store := (.E1, ⟨m, n, 0, 0, 0, 0, 0, 0, 0, 0⟩)

/-- The extended Algorithm E as a computational method. -/
def algorithmE : CompMethod where
  Q := Label × Store
  I := {q | q.1 = .E1 ∧ 0 < q.2.m ∧ 0 < q.2.n}
  Ω := {q | q.1 = .done}
  f := step
  fixes := by
    rintro ⟨l, s⟩ (h : l = .done)
    subst h
    rfl

theorem algorithmE_f : algorithmE.f = step := rfl

/-- The book's example `m = 1769`, `n = 551`: the algorithm stops with `d = 29`, `a = 5` and `b = -16`. -/
example : (step^[20] (start 1769 551)).2.d = 29 ∧ (step^[20] (start 1769 551)).2.a = 5 ∧
    (step^[20] (start 1769 551)).2.b = -16 := by
  decide

/-- Eqs. (6): `a'm + b'n = c` and `am + bn = d`. -/
def Eq6 (s : Store) : Prop :=
  s.a' * s.m + s.b' * s.n = s.c ∧ s.a * s.m + s.b * s.n = s.d

end TAOCP.S1_2_1
