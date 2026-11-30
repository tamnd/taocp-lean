/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.Algorithm.Syntax
import Cslib.Algorithms.Lean.Query.Sort.Insertion.Lemmas
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Pilot: Algorithm 5.2.1S with and without CSLib

Algorithm 5.2.1S is straight insertion. For `j = 2, ..., N` it takes the key `K = K_j` and compares it with `K_{j-1}, K_{j-2}, ...`, from the right end of the sorted part, until it finds a key that is at most `K` or it reaches the left end. The cost of interest is the number of comparisons.

Without CSLib, `S` below is the algorithm in the step format of the book, made by `knuth_algorithm`. The number of comparisons is the number of runs of step S3. The file checks it on one input with `decide`.

With CSLib, there are two programs in the query monad `FreeM (LEQuery α)`, where the cost is the number of queries and CSLib derives it from the program:

* `Cslib.Query.insertionSort` of CSLib. It inserts the first element into the sorted rest, and it compares from the left end of the sorted part, that is from the smallest key. It does not make the same comparisons as Algorithm S.
* `straight` below. It keeps the sorted part in decreasing order, so that the first comparison is with the largest key, as in step S3. It makes the same comparisons as Algorithm S.

The file proves that `straight` sorts and that it makes at most `n (n - 1) / 2` comparisons, and it shows on one input that the two CSLib programs make a different number of comparisons.
-/

namespace TAOCP.Pilot

/-! ## Without CSLib -/

/- Algorithm 5.2.1S on a list `R`. The list positions are `0, ..., N - 1`, so the key `K_i` of the book is `R.getD (i - 1) 0`. -/
knuth_algorithm S (R : List ℤ) : List ℤ where
  var j : ℕ := 2
  var i : ℕ := 0
  var K : ℤ := 0
  S1 "Loop on j." if R.length < j then halt R
  S2 "Take the key K_j." i := j - 1; K := R.getD (j - 1) 0
  S3 "Compare K with K_i." if R.getD (i - 1) 0 ≤ K then goto S5
  S4 "Move R_i one place up." R := R.set i (R.getD (i - 1) 0); i := i - 1; if 0 < i then goto S3
  S5 "Put K in place i + 1." R := R.set i K; j := j + 1; goto S1

namespace S

/-- On `[2, 1, 3]` the algorithm stops after 10 steps with `[1, 2, 3]`, and step S3 runs twice. -/
example : (run (start [2, 1, 3]) 10).1 = Label.done ∧ (run (start [2, 1, 3]) 10).2.result = [1, 2, 3] := by
  decide

example : ticks Label.S3 (start [2, 1, 3]) 10 = 2 := by decide

end S

/-! ## With CSLib -/

open Cslib Cslib.Query

variable {α : Type}

/-- Insert `x` in the list `acc`, which is in decreasing order. The query compares the key of the list with `x`, as in step S3. -/
def insertK (x : α) (acc : List α) : FreeM (LEQuery α) (List α) :=
  acc.orderedInsertM (fun a b => LEQuery.ask b a) x

/-- The loop on `j`: insert the keys of `xs` one at a time, then turn the sorted part over. -/
def straightAux : List α → List α → FreeM (LEQuery α) (List α)
  | acc, [] => pure acc.reverse
  | acc, x :: xs => do straightAux (← insertK x acc) xs

/-- Algorithm 5.2.1S as a query program. -/
def straight (xs : List α) : FreeM (LEQuery α) (List α) := straightAux [] xs

theorem length_eval_insertK (oracle : {ι : Type} → LEQuery α ι → ι) (x : α) :
    ∀ acc : List α, ((insertK x acc).eval oracle).length = acc.length + 1
  | [] => by simp [insertK]
  | b :: l => by
    have ih := length_eval_insertK oracle x l
    unfold insertK at ih ⊢
    by_cases h : oracle (.le b x) = true <;> simp [List.orderedInsertM_cons, h, ih]

/-- An insertion in a list of length `k` makes at most `k` comparisons. -/
theorem countQueries_insertK_le (oracle : {ι : Type} → LEQuery α ι → ι) (x : α) :
    ∀ acc : List α, (insertK x acc).countQueries oracle ≤ acc.length
  | [] => by simp [insertK]
  | b :: l => by
    have ih := countQueries_insertK_le oracle x l
    unfold insertK at ih ⊢
    by_cases h : oracle (.le b x) = true
    · simp [List.orderedInsertM_cons, h]
    · simp [List.orderedInsertM_cons, h]
      omega

theorem countQueries_straightAux_le (oracle : {ι : Type} → LEQuery α ι → ι) :
    ∀ (xs acc : List α),
      (straightAux acc xs).countQueries oracle ≤ ∑ t ∈ Finset.range xs.length, (acc.length + t)
  | [], acc => by simp [straightAux]
  | x :: xs, acc => by
    have h1 := countQueries_insertK_le oracle x acc
    have h2 := countQueries_straightAux_le oracle xs ((insertK x acc).eval oracle)
    rw [length_eval_insertK] at h2
    have hc : (straightAux acc (x :: xs)).countQueries oracle =
        (insertK x acc).countQueries oracle +
          (straightAux ((insertK x acc).eval oracle) xs).countQueries oracle := by
      simp [straightAux]
    have hs : ∑ t ∈ Finset.range (x :: xs).length, (acc.length + t) =
        ∑ t ∈ Finset.range xs.length, (acc.length + 1 + t) + acc.length := by
      simp only [List.length_cons, Finset.sum_range_succ', Nat.add_zero]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by omega)
    omega

/-- The worst case: Algorithm S makes at most `n (n - 1) / 2` comparisons on `n` keys. -/
theorem countQueries_straight_le (oracle : {ι : Type} → LEQuery α ι → ι) (xs : List α) :
    (straight xs).countQueries oracle ≤ xs.length * (xs.length - 1) / 2 := by
  have h := countQueries_straightAux_le oracle xs []
  simp only [List.length_nil, Nat.zero_add, Finset.sum_range_id] at h
  exact h

section Sorts

variable [LinearOrder α]

/-- The oracle that answers each query with the order of `α`. -/
abbrev ord : {ι : Type} → LEQuery α ι → ι := LEQuery.oracleOf (fun a b : α => decide (a ≤ b))

/-- The same loop with no queries, in decreasing order. -/
def straightPure : List α → List α → List α
  | acc, [] => acc.reverse
  | acc, x :: xs => straightPure (acc.orderedInsert (fun a b : α => b ≤ a) x) xs

theorem eval_insertK (x : α) :
    ∀ acc : List α, (insertK x acc).eval ord = acc.orderedInsert (fun a b : α => b ≤ a) x
  | [] => by simp [insertK]
  | b :: l => by
    have ih := eval_insertK x l
    unfold insertK at ih ⊢
    by_cases h : b ≤ x <;> simp [List.orderedInsertM_cons, List.orderedInsert_cons, h, ih]

theorem eval_straightAux : ∀ (xs acc : List α), (straightAux acc xs).eval ord = straightPure acc xs
  | [], acc => by simp [straightAux, straightPure]
  | x :: xs, acc => by
    simp [straightAux, straightPure, eval_insertK, eval_straightAux xs]

theorem straightPure_perm : ∀ (xs acc : List α), (straightPure acc xs).Perm (acc ++ xs)
  | [], acc => by simp [straightPure]
  | x :: xs, acc => by
    have hp : (acc.orderedInsert (fun a b : α => b ≤ a) x).Perm (x :: acc) :=
      List.perm_orderedInsert (r := fun a b : α => b ≤ a) (a := x) (l := acc)
    exact (straightPure_perm xs _).trans ((hp.append_right xs).trans List.perm_middle.symm)

theorem straightPure_sorted :
    ∀ (xs acc : List α), acc.Pairwise (fun a b : α => b ≤ a) →
      (straightPure acc xs).Pairwise (· ≤ ·)
  | [], acc, h => by
    simpa [straightPure, List.pairwise_reverse] using h
  | x :: xs, acc, h => by
    have : Std.Total (fun a b : α => b ≤ a) := ⟨fun a b => le_total b a⟩
    have : IsTrans α (fun a b : α => b ≤ a) := ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩
    exact straightPure_sorted xs _ (h.orderedInsert x acc)

/-- Correctness with CSLib: with the order of `α` as the oracle, `straight` returns the keys in increasing order. -/
theorem straight_correct (xs : List α) :
    ((straight xs).eval ord).Perm xs ∧ ((straight xs).eval ord).Pairwise (· ≤ ·) := by
  rw [straight, eval_straightAux]
  exact ⟨by simpa using straightPure_perm xs [], straightPure_sorted xs [] List.Pairwise.nil⟩

/-! ## The two CSLib programs on one input -/

/-- On `[2, 1, 3]`, `straight` makes 2 comparisons, as Algorithm S does, and the insertion sort of CSLib makes 3. -/
example : (straight [2, 1, 3]).countQueries (ord (α := ℤ)) = 2 := by
  simp [straight, straightAux, insertK]

example : (straight [2, 1, 3]).eval (ord (α := ℤ)) = [1, 2, 3] := by
  simp [straight, straightAux, insertK]

example : (insertionSort [2, 1, 3]).countQueries (ord (α := ℤ)) = 3 := by
  simp [insertionSort]

end Sorts

end TAOCP.Pilot
