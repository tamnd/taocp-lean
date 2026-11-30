/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.7-25 [M21]

Let `H_n^(u,v) = ∑ 1/(j^u k^v)` over `1 ≤ j ≤ k ≤ n`. Find `H_n^(0,v)` and `H_n^(u,0)`, and prove that `H_n^(u,v) + H_n^(v,u) = H_n^(u) H_n^(v) + H_n^(u+v)`. The exponents are integers, and the powers are in `ℚ`. The sum `H_n^(r)` is `hp r n` here.

(a) `H_n^(0,v) = H_n^(v-1)`.
(b) `H_n^(u,0) = (n + 1) H_n^(u) - H_n^(u-1)`.
(c) The identity.

Kinds: (a) K3, (b) K3, (c) K1.
-/

namespace TAOCP.S1_2_7.Ex25

/-- The sum `H_n^(r) = ∑_{1 ≤ k ≤ n} 1/k^r`, for an integer `r`. -/
def hp (r : ℤ) (n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) ^ r)⁻¹

/-- The sum `H_n^(u,v) = ∑_{1 ≤ j ≤ k ≤ n} 1/(j^u k^v)`. -/
def hpp (u v : ℤ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k, ((j : ℚ) ^ u)⁻¹ * ((k : ℚ) ^ v)⁻¹

namespace a

def answer (v : ℤ) (n : ℕ) : ℚ := hp (v - 1) n

def statement : Prop :=
  ∀ (v : ℤ) (n : ℕ), hpp 0 v n = answer v n

end a

namespace b

def answer (u : ℤ) (n : ℕ) : ℚ := (n + 1) * hp u n - hp (u - 1) n

def statement : Prop :=
  ∀ (u : ℤ) (n : ℕ), hpp u 0 n = answer u n

end b

namespace c

def statement : Prop :=
  ∀ (u v : ℤ) (n : ℕ), hpp u v n + hpp v u n = hp u n * hp v n + hp (u + v) n

end c

end TAOCP.S1_2_7.Ex25
