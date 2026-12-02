/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Exercise 6.4-29 [M21]

The parking problem. A one-way street has `m` places numbered `1` to `m` in the direction of driving. The `j`-th of `n` cars wants the place `a j`, takes the first free place at or after it, and drives on if there is none. The exercise asks for the number of sequences `a 1, ..., a n` with `1 ≤ a j ≤ m` for which every car is parked. The answer is `(m + 1 - n) (m + 1) ^ (n - 1)` when `n ≤ m`, and `0` when `n > m`. The statement gives the first case as `(m + 1) * count = (m + 1 - n) * (m + 1) ^ n`, so that no division or truncated subtraction by `0` occurs; the subtraction `m + 1 - n` is exact because `n ≤ m`. The preferences are `a j + 1` for `a : Fin n → Fin m`.

Kind: K3.
-/

namespace TAOCP.S6_4.Ex29

/-- One car that wants place `a`, when the places of `S` are taken: it takes the first free place from `a` up to `m`, or leaves when there is none. -/
def park (m : ℕ) (S : Finset ℕ) (a : ℕ) : Option (Finset ℕ) :=
  if h : ((Finset.Icc a m).filter (fun x => x ∉ S)).Nonempty then
    some (insert (((Finset.Icc a m).filter (fun x => x ∉ S)).min' h) S)
  else none

/-- The cars of a list of preferences park one after the other; the result is `none` when some car leaves. -/
def parkAll (m : ℕ) : List ℕ → Finset ℕ → Option (Finset ℕ)
  | [], S => some S
  | a :: l, S => (park m S a).bind (parkAll m l)

/-- The number of preference sequences for which every car is parked. -/
def count (m n : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin n → Fin m =>
    (parkAll m (List.ofFn fun j => (a j : ℕ) + 1) ∅).isSome).card

def statement : Prop :=
  ∀ m n : ℕ,
    (n ≤ m → (m + 1) * count m n = (m + 1 - n) * (m + 1) ^ n) ∧ (m < n → count m n = 0)

end TAOCP.S6_4.Ex29
