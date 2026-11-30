/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.1-12 [M25]

The exercise has two parts. The first part asks how the extended Algorithm E can accept inputs of the form `u + v√2` with integers `u` and `v`, with exact arithmetic. That part is a design in words, and the handbook gives it. The second part asks to show that the computation does not stop when `m = 1` and `n = √2`. The statement is this second part.

The algorithm on real inputs is the extended Algorithm E with `q = ⌊c/d⌋` and `r = c mod d` in step E2, where `mod` is `TAOCP.kmod`. The coefficients `a'`, `a`, `b'` and `b` stay integers.

Kind: K1.
-/

namespace TAOCP.S1_2_1.Ex12

/-- The step labels, and `done` for the output states. -/
inductive Label
  | E1
  | E2
  | E3
  | E4
  | done

/-- The variables of the algorithm on real inputs. -/
structure Store where
  m : ℝ
  n : ℝ
  a' : ℤ
  a : ℤ
  b' : ℤ
  b : ℤ
  c : ℝ
  d : ℝ
  q : ℤ
  r : ℝ

/-- One step of the extended Algorithm E on real inputs. -/
noncomputable def step : Label × Store → Label × Store
  | (.E1, s) => (.E2, { s with a' := 1, b := 1, a := 0, b' := 0, c := s.m, d := s.n })
  | (.E2, s) => (.E3, { s with q := ⌊s.c / s.d⌋, r := kmod s.c s.d })
  | (.E3, s) => if s.r = 0 then (.done, s) else (.E4, s)
  | (.E4, s) =>
      (.E2, { s with c := s.d, d := s.r, a' := s.a, a := s.a' - s.q * s.a, b' := s.b,
        b := s.b' - s.q * s.b })
  | (.done, s) => (.done, s)

/-- The input state for `m` and `n`. -/
def start (m n : ℝ) : Label × Store := (.E1, ⟨m, n, 0, 0, 0, 0, 0, 0, 0, 0⟩)

def statement : Prop :=
  ∀ k : ℕ, (step^[k] (start 1 (Real.sqrt 2))).1 ≠ .done

end TAOCP.S1_2_1.Ex12
