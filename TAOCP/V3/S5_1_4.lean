/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 5.1.4: tableaux and involutions

A Young tableau of a shape `μ : YoungDiagram` is filled with the numbers `0, ..., n - 1`, where `n` is the number of cells, each used once, so that the entries increase along every row and every column. Here `SYT μ` is the type of these fillings and `numSYT μ` is their number. The hook of a cell has the cell itself, the cells to its right in its row (the arm) and the cells below it in its column (the leg), and `hook μ c` is the number of cells in it.

The main results of the section are stated as propositions, one for each: `HookLengthFormula`, `SumSquares`, `InvolutionCount`, `Schensted` and `RSBijection`. The row insertion `insertAt`, the pair `rs` of the insertion tableau and the recording tableau, and the longest increasing subsequence `lis` are defined for them on lists of lists.

What is proved here is the count of the tableaux of the one-row shape, of the one-column shape and of the shape `(2, 1)`.
-/

open Finset

namespace TAOCP.S5_1_4

/-! ### Shapes and tableaux -/

/-- The rectangular shape with `m` rows and `n` columns. -/
def rectangle (m n : ℕ) : YoungDiagram where
  cells := range m ×ˢ range n
  isLowerSet := by
    intro a b hab ha
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at ha ⊢
    exact ⟨lt_of_le_of_lt hab.1 ha.1, lt_of_le_of_lt hab.2 ha.2⟩

/-- The shape `(2, 1)`: two cells in the first row and one below the first. -/
def hookShape : YoungDiagram where
  cells := {(0, 0), (0, 1), (1, 0)}
  isLowerSet := by
    intro a b hab ha
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    obtain ⟨h1, h2⟩ := hab
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] at ha ⊢
    simp only at h1 h2
    omega

theorem card_rectangle (m n : ℕ) : (rectangle m n).card = m * n := by
  simp [YoungDiagram.card, rectangle]

/-- A standard Young tableau of shape `μ`: a bijection from the cells onto `0, ..., n - 1` that
increases when a cell moves to the right or down. -/
def SYT (μ : YoungDiagram) : Type :=
  {T : μ.cells → Fin μ.card // Function.Bijective T ∧
    ∀ c d : μ.cells, c.1.1 ≤ d.1.1 → c.1.2 ≤ d.1.2 → c ≠ d → T c < T d}

/-- The number of standard Young tableaux of shape `μ`. -/
noncomputable def numSYT (μ : YoungDiagram) : ℕ := Nat.card (SYT μ)

/-- The arm of the cell `(i, j)`: the cells to its right in its row. -/
def arm (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := μ.rowLen c.1 - c.2 - 1

/-- The leg of the cell `(i, j)`: the cells below it in its column. -/
def leg (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := μ.colLen c.2 - c.1 - 1

/-- The hook length of a cell: one more than the sum of its arm and its leg. -/
def hook (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := arm μ c + leg μ c + 1

instance (μ : YoungDiagram) : Fintype (SYT μ) := by
  unfold SYT
  exact inferInstance

/-! ### Counting tableaux of small shapes -/

/-- If the cells of a shape are totally ordered by moving right and down, there is at most one
tableau: the entry of a cell is the number of cells before it. -/
theorem subsingleton_syt_of_chain (μ : YoungDiagram)
    (h : ∀ c d : μ.cells,
      (c.1.1 ≤ d.1.1 ∧ c.1.2 ≤ d.1.2) ∨ (d.1.1 ≤ c.1.1 ∧ d.1.2 ≤ c.1.2)) :
    Subsingleton (SYT μ) := by
  classical
  have key : ∀ (T : SYT μ) (c : μ.cells), (T.1 c : ℕ) =
      #(univ.filter fun d : μ.cells => d ≠ c ∧ d.1.1 ≤ c.1.1 ∧ d.1.2 ≤ c.1.2) := by
    intro T c
    obtain ⟨T, hb, hm⟩ := T
    have hset : ∀ d : μ.cells, T d < T c ↔ (d ≠ c ∧ d.1.1 ≤ c.1.1 ∧ d.1.2 ≤ c.1.2) := by
      intro d
      constructor
      · intro hlt
        have hne : d ≠ c := fun e => by subst e; exact lt_irrefl _ hlt
        refine ⟨hne, ?_⟩
        rcases h d c with hd | hd
        · exact hd
        · exact absurd (hm c d hd.1 hd.2 hne.symm) (not_lt.2 hlt.le)
      · rintro ⟨hne, h1, h2⟩
        exact hm d c h1 h2 hne
    have hfin : (univ.filter fun x : Fin μ.card => x < T c) = Finset.Iio (T c) := by
      ext x; simp
    symm
    calc #(univ.filter fun d : μ.cells => d ≠ c ∧ d.1.1 ≤ c.1.1 ∧ d.1.2 ≤ c.1.2)
        = #(univ.filter fun x : Fin μ.card => x < T c) := by
          refine Finset.card_bij (fun d _ => T d) ?_ ?_ ?_
          · intro d hd
            simp only [mem_filter, mem_univ, true_and] at hd ⊢
            exact (hset d).2 hd
          · intro a _ b _ hab
            exact hb.1 hab
          · intro x hx
            simp only [mem_filter, mem_univ, true_and] at hx
            obtain ⟨d, rfl⟩ := hb.2 x
            exact ⟨d, by simpa using (hset d).1 hx, rfl⟩
      _ = T c := by rw [hfin, Fin.card_Iio]
  exact ⟨fun T T' => Subtype.ext (funext fun c => Fin.ext ((key T c).trans (key T' c).symm))⟩

theorem numSYT_rectangle_one_left (n : ℕ) : numSYT (rectangle 1 n) = 1 := by
  have hmem : ∀ c : (rectangle 1 n).cells, c.1.1 = 0 ∧ c.1.2 < n := by
    intro c
    have := c.2
    simp only [rectangle, mem_product, mem_range] at this
    omega
  have hcard : (rectangle 1 n).card = n := by simp [card_rectangle]
  rw [numSYT, Nat.card_eq_one_iff_unique]
  refine ⟨subsingleton_syt_of_chain _ ?_, ⟨?_⟩⟩
  · intro c d
    have := hmem c
    have := hmem d
    omega
  · refine ⟨fun c => ⟨c.1.2, by rw [hcard]; exact (hmem c).2⟩, ?_, ?_⟩
    · have hinj : Function.Injective
          (fun c : (rectangle 1 n).cells => (⟨c.1.2, by rw [hcard]; exact (hmem c).2⟩ :
            Fin (rectangle 1 n).card)) := by
        intro c d hcd
        have h2 : c.1.2 = d.1.2 := by simpa using hcd
        exact Subtype.ext (Prod.ext (by rw [(hmem c).1, (hmem d).1]) h2)
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
      simp
    · intro c d h1 h2 hne
      have h3 : c.1.2 ≠ d.1.2 := fun e =>
        hne (Subtype.ext (Prod.ext (by rw [(hmem c).1, (hmem d).1]) e))
      show c.1.2 < d.1.2
      omega

theorem numSYT_rectangle_one_right (n : ℕ) : numSYT (rectangle n 1) = 1 := by
  have hmem : ∀ c : (rectangle n 1).cells, c.1.2 = 0 ∧ c.1.1 < n := by
    intro c
    have := c.2
    simp only [rectangle, mem_product, mem_range] at this
    omega
  have hcard : (rectangle n 1).card = n := by simp [card_rectangle]
  rw [numSYT, Nat.card_eq_one_iff_unique]
  refine ⟨subsingleton_syt_of_chain _ ?_, ⟨?_⟩⟩
  · intro c d
    have := hmem c
    have := hmem d
    omega
  · refine ⟨fun c => ⟨c.1.1, by rw [hcard]; exact (hmem c).2⟩, ?_, ?_⟩
    · have hinj : Function.Injective
          (fun c : (rectangle n 1).cells => (⟨c.1.1, by rw [hcard]; exact (hmem c).2⟩ :
            Fin (rectangle n 1).card)) := by
        intro c d hcd
        have h2 : c.1.1 = d.1.1 := by simpa using hcd
        exact Subtype.ext (Prod.ext h2 (by rw [(hmem c).1, (hmem d).1]))
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
      simp
    · intro c d h1 h2 hne
      have h3 : c.1.1 ≠ d.1.1 := fun e =>
        hne (Subtype.ext (Prod.ext e (by rw [(hmem c).1, (hmem d).1])))
      show c.1.1 < d.1.1
      omega

theorem numSYT_hookShape : numSYT hookShape = 2 := by
  rw [numSYT, Nat.card_eq_fintype_card]
  unfold SYT
  rw [Fintype.card_subtype]
  decide +kernel

/-! ### The main results, stated -/

/-- The hook length formula: `n!` is the number of tableaux times the product of the hook lengths. -/
def HookLengthFormula : Prop :=
  ∀ μ : YoungDiagram, numSYT μ * ∏ c ∈ μ.cells, hook μ c = (μ.card).factorial

/-- The tableaux of the shape with two rows of `n` cells are counted by the Catalan number. -/
def CatalanTwoRows : Prop :=
  ∀ n : ℕ, numSYT (rectangle 2 n) = catalan n

/-- The shapes of `n` cells and the sum of the squares of the numbers of their tableaux. -/
def SumSquares : Prop :=
  ∀ n : ℕ, ∑ᶠ μ ∈ {μ : YoungDiagram | μ.card = n}, numSYT μ ^ 2 = n.factorial

/-- The number of involutions of `n` letters is the number of all tableaux with `n` cells. -/
def InvolutionCount : Prop :=
  ∀ n : ℕ, Nat.card {σ : Equiv.Perm (Fin n) // σ * σ = 1} =
    ∑ᶠ μ ∈ {μ : YoungDiagram | μ.card = n}, numSYT μ

/-! ### Row insertion -/

/-- Insert `x` into a row that increases strictly. The result is the entry that is bumped, if any,
and the new row. -/
def bump (x : ℕ) : List ℕ → Option ℕ × List ℕ
  | [] => (none, [x])
  | a :: t =>
    if x < a then (some a, x :: t)
    else
      match bump x t with
      | (y, t') => (y, a :: t')

/-- Insert `x` into a tableau given as a list of rows. The result is the new tableau and the
number of the row that gained a cell. -/
def insertAt (x : ℕ) : List (List ℕ) → List (List ℕ) × ℕ
  | [] => ([[x]], 0)
  | r :: rs =>
    match bump x r with
    | (none, r') => (r' :: rs, 0)
    | (some y, r') =>
      match insertAt y rs with
      | (rs', i) => (r' :: rs', i + 1)

/-- Put `k` at the end of row `i` of a tableau; a row `i` equal to the number of rows is new. -/
def appendAt (k : ℕ) : ℕ → List (List ℕ) → List (List ℕ)
  | 0, [] => [[k]]
  | 0, r :: rs => (r ++ [k]) :: rs
  | _ + 1, [] => []
  | i + 1, r :: rs => r :: appendAt k i rs

/-- The insertion tableau and the recording tableau of a word. The recording tableau has the entry
`k` in the cell that the `k`-th letter added. -/
def rs (w : List ℕ) : List (List ℕ) × List (List ℕ) :=
  let s := w.foldl (fun (s : List (List ℕ) × List (List ℕ) × ℕ) x =>
    let p := insertAt x s.1
    (p.1, appendAt (s.2.2 + 1) p.2 s.2.1, s.2.2 + 1)) ([], [], 0)
  (s.1, s.2.1)

/-- The shape of a tableau given as a list of rows. -/
def shape (T : List (List ℕ)) : List ℕ := T.map List.length

/-- The length of the longest strictly increasing subsequence of a word. -/
def lis (w : List ℕ) : ℕ :=
  ((w.sublists.filter fun s => decide (s.Pairwise (· < ·))).map List.length).foldr max 0

/-- A list of rows is a standard tableau on `1, ..., n`: the rows are not empty and do not get
longer, the entries increase along rows and down columns, and each of `1, ..., n` occurs once. -/
def IsStd (n : ℕ) (T : List (List ℕ)) : Prop :=
  (∀ r ∈ T, r ≠ []) ∧
  (T.map List.length).Pairwise (· ≥ ·) ∧
  (∀ r ∈ T, r.Pairwise (· < ·)) ∧
  (∀ (i j a b : ℕ) (r₁ r₂ : List ℕ), T[i]? = some r₁ → T[i + 1]? = some r₂ →
    r₁[j]? = some a → r₂[j]? = some b → a < b) ∧
  T.flatten.Perm (List.range' 1 n)

/-- Schensted's theorem: the first row of the insertion tableau of a permutation is as long as the
longest increasing subsequence. -/
def Schensted : Prop :=
  ∀ w : List ℕ, w.Nodup → ((rs w).1.headD []).length = lis w

/-- The Robinson-Schensted correspondence: the permutations of `1, ..., n` go bijectively to the
pairs of standard tableaux of `n` cells with the same shape. -/
def RSBijection : Prop :=
  ∀ n : ℕ, Set.BijOn rs {w : List ℕ | w.Perm (List.range' 1 n)}
    {p : List (List ℕ) × List (List ℕ) | IsStd n p.1 ∧ IsStd n p.2 ∧ shape p.1 = shape p.2}

end TAOCP.S5_1_4
