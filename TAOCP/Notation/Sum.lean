/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Sums with a relation under the sign

The book writes `∑_{R(j)} a_j` for the sum of `a_j` over all integers `j` with the property `R(j)` (Section 1.2.3). When only finitely many terms are not zero, this is `finsum` of Mathlib, written `∑ᶠ (j) (_ : R j), a j`. When the range is a finite set, it is `Finset.sum`, written `∑ j ∈ s, a j`. A statement uses `Finset.sum` when the range is an interval with explicit ends, and `finsum` when the book sums over all integers and the support is finite.

`finsum` gives zero when the support is infinite. A statement with `finsum` therefore also states that the support is finite, or the sum is over a set that is finite by construction.
-/

namespace TAOCP

variable {α M : Type*} [AddCommMonoid M]

/-- A sum over all indices with a finite support is a `Finset.sum` over any finite set that holds the support. -/
theorem finsum_eq_finsetSum (a : α → M) (s : Finset α) (h : ∀ j, a j ≠ 0 → j ∈ s) :
    ∑ᶠ j, a j = ∑ j ∈ s, a j :=
  finsum_eq_sum_of_support_subset a fun j hj => h j hj

end TAOCP
