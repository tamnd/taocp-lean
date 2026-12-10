/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_5

/-!
# Exercise 6.5-8 [M32]

For a set `S` of records of `m` bits, `f_t(S)` counts the basic queries with `t` specified bits whose answer meets `S`, and `f_t(s, m)` is the least `f_t(S)` over the sets of `s` records. The exercise asks to prove (a) the recurrence `f_t(s, m) = f_t(⌈s/2⌉, m - 1) + f_(t-1)(⌈s/2⌉, m - 1) + f_(t-1)(⌊s/2⌋, m - 1)` for `t, m ≥ 1` and `s ≤ 2 ^ m`, and (b) that a hash function into `2 ^ n` lists of `2 ^ (m - n)` records reaches the lower bound `2 ^ n f_t(2 ^ (m - n), m)` on the total number of list reads when every list is a subcube.

The statement of (b) is the key fact: a subcube, the answer of a basic query with `n` specified bits, attains the least value `f_t(2 ^ (m - n), m)`. The total of a hash function is the sum of `f_t` over its lists, so this is the claim. The subtractions `m - 1`, `t - 1` and `m - n` are exact under the hypotheses `1 ≤ m`, `1 ≤ t` and `n ≤ m`; `⌈s/2⌉` is `(s + 1) / 2` and `⌊s/2⌋` is `s / 2`. The conventions for `m = 0` follow from the definitions.

Kind: K1.
-/

namespace TAOCP.S6_5.Ex8

open Finset

/-- The number `f_t(S)` of basic queries with `t` specified bits that some record of `S` satisfies. -/
def fS (t m : ℕ) (S : Finset (Record (Fin m))) : ℕ :=
  (univ.filter (fun q : Query (Fin m) => nspec q = t ∧ ∃ x ∈ S, Sat q x)).card

/-- The least value `f_t(s, m)` over the sets of `s` records. -/
noncomputable def fmin (t s m : ℕ) : ℕ :=
  sInf ((fun S => fS t m S) '' {S : Finset (Record (Fin m)) | S.card = s})

def statement : Prop :=
  (∀ t s m : ℕ, 1 ≤ t → 1 ≤ m → s ≤ 2 ^ m →
    fmin t s m = fmin t ((s + 1) / 2) (m - 1) + fmin (t - 1) ((s + 1) / 2) (m - 1) +
      fmin (t - 1) (s / 2) (m - 1)) ∧
  ∀ t m n : ℕ, n ≤ m → ∀ q : Query (Fin m), nspec q = n →
    fS t m (univ.filter (Sat q)) = fmin t (2 ^ (m - n)) m

end TAOCP.S6_5.Ex8
