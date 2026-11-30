/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.5-3 [10]

Method 1 builds the permutations of `{1, ..., n}` from a permutation of `{1, ..., n-1}` by inserting `n` in each of the `n` places, from the left end to the right end. Method 2 appends `k` for `k = 1, ..., n` and then adds 1 to each earlier entry that is at least `k`. Find the permutations of `{1, 2, 3, 4, 5}` that these methods build from `3 1 2 4`. The answers are the lists in the order of the construction.

(a) Method 1.
(b) Method 2.

Kind: K3 for each part.
-/

namespace TAOCP.S1_2_5.Ex3

/-- Method 1: the number `n` is inserted at the places `0, ..., n - 1` of the list `l`. -/
def method1 (n : ℕ) (l : List ℕ) : List (List ℕ) :=
  (List.range n).map fun i => l.take i ++ [n] ++ l.drop i

/-- Method 2: for `k = 1, ..., n`, the entries that are at least `k` are increased by 1 and `k` is appended. -/
def method2 (n : ℕ) (l : List ℕ) : List (List ℕ) :=
  (List.range n).map fun i => (l.map fun a => if i + 1 ≤ a then a + 1 else a) ++ [i + 1]

namespace a

def answer : List (List ℕ) :=
  [[5, 3, 1, 2, 4], [3, 5, 1, 2, 4], [3, 1, 5, 2, 4], [3, 1, 2, 5, 4], [3, 1, 2, 4, 5]]

def statement : Prop :=
  method1 5 [3, 1, 2, 4] = answer

end a

namespace b

def answer : List (List ℕ) :=
  [[4, 2, 3, 5, 1], [4, 1, 3, 5, 2], [4, 1, 2, 5, 3], [3, 1, 2, 5, 4], [3, 1, 2, 4, 5]]

def statement : Prop :=
  method2 5 [3, 1, 2, 4] = answer

end b

end TAOCP.S1_2_5.Ex3
