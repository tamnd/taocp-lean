/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_2_4

/-!
# Exercise 6.2.4-1 [10]

The `B`-tree of order 7 of Figure 30 has the root `[233 449]`, three pages below it and sixteen pages of keys under those, with 80 keys in all. Insert the key 613 by the plain splitting rule, with no overflow technique, and give the tree that results. The answer is a tree of three levels of pages: the root `[233 449 677]`, the middle pages `[031 097 137 191]`, `[283 353 401]`, `[499 599 631]` and `[773 829 883]`, and the bottom pages as before except that `[607 617 631 643 653 661]` becomes `[607 613 617]` and `[643 653 661]`, and `[691 ...]` to `[907 ...]` go under the last middle page.

Kind: K1.
-/

namespace TAOCP.S6_2_4.Ex1

open TAOCP.S6_2_4

/-- A bottom page with the given keys, all of whose children are empty leaves. -/
def bottom (ks : List ℕ) : BT ℕ 1 := node (ks.map fun _ => PUnit.unit) ks PUnit.unit

/-- The tree of Figure 30. -/
def fig30 : BT ℕ 3 :=
  node
    [node [bottom [11, 17, 23], bottom [41, 47, 59, 67, 73, 83], bottom [103, 109, 127],
        bottom [149, 157, 167, 179]] [31, 97, 137, 191] (bottom [197, 211, 227]),
     node [bottom [241, 257, 269, 277], bottom [307, 313, 331, 347], bottom [367, 379, 389]]
        [283, 353, 401] (bottom [419, 431, 439])]
    [233, 449]
    (node [bottom [461, 467, 487], bottom [509, 523, 547, 563, 571, 587],
        bottom [607, 617, 631, 643, 653, 661], bottom [691, 709, 727, 739, 751, 761],
        bottom [797, 811, 823], bottom [853, 859, 877]] [499, 599, 677, 773, 829, 883]
      (bottom [907, 919, 937, 947, 967]))

/-- The tree after the insertion of 613 by the plain rule. -/
def fig30After : BT ℕ 3 :=
  node
    [node [bottom [11, 17, 23], bottom [41, 47, 59, 67, 73, 83], bottom [103, 109, 127],
        bottom [149, 157, 167, 179]] [31, 97, 137, 191] (bottom [197, 211, 227]),
     node [bottom [241, 257, 269, 277], bottom [307, 313, 331, 347], bottom [367, 379, 389]]
        [283, 353, 401] (bottom [419, 431, 439]),
     node [bottom [461, 467, 487], bottom [509, 523, 547, 563, 571, 587],
        bottom [607, 613, 617]] [499, 599, 631] (bottom [643, 653, 661])]
    [233, 449, 677]
    (node [bottom [691, 709, 727, 739, 751, 761], bottom [797, 811, 823],
        bottom [853, 859, 877]] [773, 829, 883] (bottom [907, 919, 937, 947, 967]))

/-- Inserting 613 into the tree of Figure 30 with the splitting algorithm of order 7 gives the
tree `fig30After`, of the same height. -/
def statement : Prop :=
  insert 7 613 (⟨3, fig30⟩ : Σ h : ℕ, BT ℕ h) = ⟨3, fig30After⟩

end TAOCP.S6_2_4.Ex1
