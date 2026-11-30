/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.Notation

/-!
# Exercise 1.2.1-15 [HM28]

The exercise is about well-orderings. A relation `≺` on a set `S` is a well-ordering when (i) it is transitive, (ii) for all `x` and `y` exactly one of `x ≺ y`, `x = y` and `y ≺ x` holds, and (iii) every nonempty subset `A` has an element `x` with `x ≺ y` or `x = y` for all `y` in `A`. The file writes these three conditions as `Transitive'`, `Trichotomous'` and `HasLeast`, and does not use the well-orders of Mathlib.

(a) The integers are not well-ordered by `<`.
(b) Give a well-ordering of the integers.
(c) Are the nonnegative reals well-ordered by `<`?
(d) For a well-ordering of `S` and `n > 0`, is the lexicographic order a well-ordering of the `n`-tuples of `S`?
(e) Is the lexicographic order a well-ordering of the nonempty finite sequences of `S`, where a proper prefix comes first?
(f) A relation is a well-ordering if and only if it has (i) and (ii) and there is no infinite sequence `x₁, x₂, ...` with `x_{j+1} ≺ x_j` for all `j`.
(g) Induction on a well-ordered set: if `P(x)` follows from `P(y)` for all `y ≺ x`, then `P(x)` holds for all `x`.

The book's tuples start at index 1. In (d) a tuple is a function on `Fin n`, so the index is shifted by one. In (e) a sequence is a nonempty list, and the index of the list starts at 0.

Kinds: (a) K1, (b) K3, (c) K2, (d) K2, (e) K2, (f) K1, (g) K1.
-/

namespace TAOCP.S1_2_1.Ex15

/-- Condition (i). -/
def Transitive' {S : Type} (r : S → S → Prop) : Prop :=
  ∀ x y z, r x y → r y z → r x z

/-- Condition (ii): exactly one of the three cases. -/
def Trichotomous' {S : Type} (r : S → S → Prop) : Prop :=
  ∀ x y, (r x y ∧ x ≠ y ∧ ¬r y x) ∨ (¬r x y ∧ x = y ∧ ¬r y x) ∨ (¬r x y ∧ x ≠ y ∧ r y x)

/-- Condition (iii). -/
def HasLeast {S : Type} (r : S → S → Prop) : Prop :=
  ∀ A : Set S, A.Nonempty → ∃ x ∈ A, ∀ y ∈ A, r x y ∨ x = y

/-- The book's well-ordering: (i), (ii) and (iii). -/
def IsWellOrdering {S : Type} (r : S → S → Prop) : Prop :=
  Transitive' r ∧ Trichotomous' r ∧ HasLeast r

/-- The lexicographic order of part (d) on the `n`-tuples. -/
def lexTuple {S : Type} (r : S → S → Prop) (n : ℕ) (x y : Fin n → S) : Prop :=
  ∃ k : Fin n, (∀ j : Fin n, j < k → x j = y j) ∧ r (x k) (y k)

/-- The order of part (e) on the finite sequences. -/
def lexSeq {S : Type} (r : S → S → Prop) (x y : List S) : Prop :=
  (∃ k, k < x.length ∧ k < y.length ∧ (∀ j, j < k → x[j]? = y[j]?) ∧
      ∃ u v, x[k]? = some u ∧ y[k]? = some v ∧ r u v) ∨
    (x.length < y.length ∧ ∀ j, j < x.length → x[j]? = y[j]?)

namespace a

def statement : Prop := ¬IsWellOrdering (fun x y : ℤ => x < y)

end a

namespace b

/-- The order `0, -1, 1, -2, 2, ...`: first by absolute value, and the negative number first. -/
def answer : ℤ → ℤ → Prop := fun x y => |x| < |y| ∨ (|x| = |y| ∧ x < 0 ∧ 0 < y)

def statement : Prop := IsWellOrdering answer

end b

namespace c

def answer : Bool := false

def statement : Prop :=
  IsWellOrdering (fun x y : {x : ℝ // 0 ≤ x} => x.1 < y.1) ↔ answer = true

end c

namespace d

def answer : Bool := true

def statement : Prop :=
  (∀ (S : Type) (r : S → S → Prop), IsWellOrdering r →
    ∀ n : ℕ, 0 < n → IsWellOrdering (lexTuple r n)) ↔ answer = true

end d

namespace e

def answer : Bool := false

def statement : Prop :=
  (∀ (S : Type) (r : S → S → Prop), IsWellOrdering r →
    IsWellOrdering (fun x y : {l : List S // l ≠ []} => lexSeq r x.1 y.1)) ↔ answer = true

end e

namespace f

def statement : Prop :=
  ∀ (S : Type) (r : S → S → Prop), IsWellOrdering r ↔
    (Transitive' r ∧ Trichotomous' r ∧ ¬∃ x : ℕ → S, ∀ j, r (x (j + 1)) (x j))

end f

namespace g

def statement : Prop :=
  ∀ (S : Type) (r : S → S → Prop), IsWellOrdering r → ∀ P : S → Prop,
    (∀ x, (∀ y, r y x → P y) → P x) → ∀ x, P x

end g

end TAOCP.S1_2_1.Ex15
