/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.Algorithm.CompMethod
import Mathlib.Data.Int.Init
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.WellFounded
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.GCD

/-!
# Section 1.2.1: Algorithm E, the extended form

Section 1.2.1 extends Euclid's algorithm. For positive integers `m` and `n` it finds `d = gcd(m, n)` and integers `a` and `b` with `am + bn = d`. The variables are `a'`, `a`, `b'`, `b`, `c`, `d`, `q` and `r`. The steps are:

* E1 (start): `a' ← 1`, `b ← 1`, `a ← 0`, `b' ← 0`, `c ← m`, `d ← n`;
* E2 (divide): `q` and `r` get the quotient and the remainder of `c` divided by `d`;
* E3 (test): if `r = 0`, stop; then `am + bn = d`;
* E4 (next): `c ← d`, `d ← r`, and the pairs `(a', a)` and `(b', b)` become `(a, a' - qa)` and `(b, b' - qb)`; go back to E2.

The book proves the algorithm with the assertions of its Fig. 4. Eqs. (6) are the two equations `a'm + b'n = c` and `am + bn = d`. This file writes the algorithm in step format, with the label `done` for the output states.
-/

namespace TAOCP.S1_2_1

/-- The step labels of the extended Algorithm E, and `done` for the output states. -/
inductive Label
  | E1
  | E2
  | E3
  | E4
  | done
  deriving DecidableEq, Repr

/-- The variables of the extended Algorithm E. The inputs `m`, `n` and the values `c`, `d`, `q`, `r` are natural numbers. The coefficients can be negative, so they are integers. -/
structure Store where
  m : ℕ
  n : ℕ
  a' : ℤ
  a : ℤ
  b' : ℤ
  b : ℤ
  c : ℕ
  d : ℕ
  q : ℕ
  r : ℕ
  deriving DecidableEq, Repr

/-- The step E4 on the store. -/
def Store.e4 (s : Store) : Store :=
  { s with c := s.d, d := s.r, a' := s.a, a := s.a' - s.q * s.a, b' := s.b, b := s.b' - s.q * s.b }

/-- One step of the extended Algorithm E. -/
def step : Label × Store → Label × Store
  | (.E1, s) => (.E2, { s with a' := 1, b := 1, a := 0, b' := 0, c := s.m, d := s.n })
  | (.E2, s) => (.E3, { s with q := s.c / s.d, r := s.c % s.d })
  | (.E3, s) => if s.r = 0 then (.done, s) else (.E4, s)
  | (.E4, s) => (.E2, s.e4)
  | (.done, s) => (.done, s)

/-- The input state for `m` and `n`. The other variables start at zero. -/
def start (m n : ℕ) : Label × Store := (.E1, ⟨m, n, 0, 0, 0, 0, 0, 0, 0, 0⟩)

/-- The extended Algorithm E as a computational method. -/
def algorithmE : CompMethod where
  Q := Label × Store
  I := {q | q.1 = .E1 ∧ 0 < q.2.m ∧ 0 < q.2.n}
  Ω := {q | q.1 = .done}
  f := step
  fixes := by
    rintro ⟨l, s⟩ (h : l = .done)
    subst h
    rfl

theorem algorithmE_f : algorithmE.f = step := rfl

/-- The book's example `m = 1769`, `n = 551`: the algorithm stops with `d = 29`, `a = 5` and `b = -16`. -/
example : (step^[20] (start 1769 551)).2.d = 29 ∧ (step^[20] (start 1769 551)).2.a = 5 ∧
    (step^[20] (start 1769 551)).2.b = -16 := by
  decide

/-- Eqs. (6): `a'm + b'n = c` and `am + bn = d`. -/
def Eq6 (s : Store) : Prop :=
  s.a' * s.m + s.b' * s.n = s.c ∧ s.a * s.m + s.b * s.n = s.d

/-- The assertion that holds at each label of Algorithm E, for the inputs `m` and `n`. At E1 only the inputs are known. From E2 on, Eqs. (6) hold and `gcd c d` is `gcd m n`. At E3 and E4 the step E2 has set `q` and `r`. At E4 the remainder is not zero. At the output, `d` is the gcd. -/
def AlgInv (m n : ℕ) : Label × Store → Prop
  | (.E1, s) => s.m = m ∧ s.n = n ∧ 0 < n
  | (.E2, s) => s.m = m ∧ s.n = n ∧ Eq6 s ∧ 0 < s.d ∧ Nat.gcd s.c s.d = Nat.gcd m n
  | (.E3, s) => s.m = m ∧ s.n = n ∧ Eq6 s ∧ 0 < s.d ∧ Nat.gcd s.c s.d = Nat.gcd m n ∧
      s.q = s.c / s.d ∧ s.r = s.c % s.d
  | (.E4, s) => s.m = m ∧ s.n = n ∧ Eq6 s ∧ 0 < s.d ∧ Nat.gcd s.c s.d = Nat.gcd m n ∧
      s.q = s.c / s.d ∧ s.r = s.c % s.d ∧ s.r ≠ 0
  | (.done, s) => s.m = m ∧ s.n = n ∧ Eq6 s ∧ s.d = Nat.gcd m n

/-- One step of Algorithm E keeps the assertions of Fig. 4 true. -/
theorem algInv_step (m n : ℕ) : ∀ x : Label × Store, AlgInv m n x → AlgInv m n (step x) := by
  rintro ⟨l, s⟩ h
  cases l with
  | E1 =>
    obtain ⟨h1, h2, hn⟩ := h
    simp [step, AlgInv, Eq6, h1, h2, hn]
  | E2 =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    show AlgInv m n (Label.E3, { s with q := s.c / s.d, r := s.c % s.d })
    exact ⟨h1, h2, h3, h4, h5, rfl, rfl⟩
  | E3 =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    by_cases hr : s.r = 0
    · have e : step (Label.E3, s) = (Label.done, s) := by simp [step, hr]
      rw [e]
      refine ⟨h1, h2, h3, ?_⟩
      have hd : s.d ∣ s.c := Nat.dvd_of_mod_eq_zero (h7 ▸ hr)
      rw [← h5]
      exact (Nat.gcd_eq_right hd).symm
    · have e : step (Label.E3, s) = (Label.E4, s) := by simp [step, hr]
      rw [e]
      exact ⟨h1, h2, h3, h4, h5, h6, h7, hr⟩
  | E4 =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    show AlgInv m n (Label.E2, s.e4)
    have hc : (s.c : ℤ) = s.d * s.q + s.r := by
      have := Nat.div_add_mod s.c s.d
      rw [← h6, ← h7] at this
      exact_mod_cast this.symm
    refine ⟨h1, h2, ⟨?_, ?_⟩, Nat.pos_of_ne_zero h8, ?_⟩
    · exact h3.2
    · show (s.a' - s.q * s.a) * (s.m : ℤ) + (s.b' - s.q * s.b) * (s.n : ℤ) = (s.r : ℤ)
      linear_combination h3.1 - (s.q : ℤ) * h3.2 + hc
    · show Nat.gcd s.d s.r = _
      rw [← h5, h7, Nat.gcd_comm s.d (s.c % s.d), ← Nat.gcd_rec, Nat.gcd_comm]
  | done => exact h

/-- Algorithm E on inputs `m` and `n > 0` keeps the assertions at every step. -/
theorem algInv_iterate (m n : ℕ) (hn : 0 < n) :
    ∀ k : ℕ, AlgInv m n (step^[k] (start m n)) := by
  intro k
  induction k with
  | zero => exact ⟨rfl, rfl, hn⟩
  | succ k ih => rw [Function.iterate_succ_apply']; exact algInv_step m n _ ih

/-- Eqs. (6) of Section 1.2.1 hold at every step after E1. -/
theorem eq6_invariant (m n : ℕ) (hn : 0 < n) (k : ℕ)
    (hk : (step^[k] (start m n)).1 ≠ Label.E1) : Eq6 (step^[k] (start m n)).2 := by
  have h := algInv_iterate m n hn k
  generalize step^[k] (start m n) = x at h hk
  obtain ⟨l, s⟩ := x
  cases l with
  | E1 => exact absurd rfl hk
  | E2 => exact h.2.2.1
  | E3 => exact h.2.2.1
  | E4 => exact h.2.2.1
  | done => exact h.2.2.1

/-- A measure that goes down at each step of Algorithm E after E1. -/
def phi : Label × Store → ℕ
  | (.E1, _) => 0
  | (.E2, s) => 4 * s.d + 3
  | (.E3, s) => 4 * s.d + 2
  | (.E4, s) => 4 * s.d + 1
  | (.done, s) => 4 * s.d

theorem phi_step_lt (m n : ℕ) : ∀ x : Label × Store, AlgInv m n x → x.1 ≠ Label.E1 →
    x.1 ≠ Label.done → phi (step x) < phi x := by
  rintro ⟨l, s⟩ h h1 h2
  cases l with
  | E1 => exact absurd rfl h1
  | E2 => show 4 * s.d + 2 < 4 * s.d + 3; omega
  | E3 =>
    by_cases hr : s.r = 0
    · have e : step (Label.E3, s) = (Label.done, s) := by simp [step, hr]
      rw [e]; show 4 * s.d < 4 * s.d + 2; omega
    · have e : step (Label.E3, s) = (Label.E4, s) := by simp [step, hr]
      rw [e]; show 4 * s.d + 1 < 4 * s.d + 2; omega
  | E4 =>
    obtain ⟨_, _, _, h4, _, _, h7, _⟩ := h
    have : s.r < s.d := by rw [h7]; exact Nat.mod_lt _ h4
    show 4 * s.r + 3 < 4 * s.d + 1
    omega
  | done => exact absurd rfl h2

/-- Algorithm E stops for every input `m` and `n > 0`. -/
theorem algorithmE_halts (m n : ℕ) (hn : 0 < n) : ∃ k, (step^[k] (start m n)).1 = Label.done := by
  have key : ∀ N : ℕ, ∀ x : Label × Store, phi x < N → AlgInv m n x → x.1 ≠ Label.E1 →
      ∃ k, (step^[k] x).1 = Label.done := by
    intro N
    induction N with
    | zero => intro x hx; omega
    | succ N ih =>
      intro x hx hI hne
      by_cases hd : x.1 = Label.done
      · exact ⟨0, hd⟩
      · have hlt := phi_step_lt m n x hI hne hd
        have hne' : (step x).1 ≠ Label.E1 := by
          obtain ⟨l, s⟩ := x
          cases l <;> simp [step] <;> split_ifs <;> simp
        obtain ⟨k, hk⟩ := ih (step x) (by omega) (algInv_step m n x hI) hne'
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have h1 : AlgInv m n (step (start m n)) := algInv_step m n _ (algInv_iterate m n hn 0)
  obtain ⟨k, hk⟩ := key (phi (step (start m n)) + 1) (step (start m n)) (Nat.lt_succ_self _) h1
    (by simp [step, start])
  exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- Algorithm E of Section 1.2.1: when it stops, `a m + b n` is the gcd of `m` and `n`, and `d` is the gcd. -/
theorem algorithmE_correct (m n : ℕ) (hn : 0 < n) (k : ℕ)
    (hk : (step^[k] (start m n)).1 = Label.done) :
    (step^[k] (start m n)).2.d = Nat.gcd m n ∧
      (step^[k] (start m n)).2.a * m + (step^[k] (start m n)).2.b * n = (Nat.gcd m n : ℤ) := by
  have h := algInv_iterate m n hn k
  generalize step^[k] (start m n) = x at h hk
  obtain ⟨l, s⟩ := x
  simp only at hk
  subst hk
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h4, ?_⟩
  have := h3.2
  rw [h1, h2] at this
  simp only
  rw [this, h4]

/-- Eq. (2) of Section 1.2.1: the sum of the first `n` odd numbers is `n ^ 2`. -/
theorem eq2 (n : ℕ) : ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Eq. (5) of Section 1.2.1: the golden ratio satisfies `1 + φ = φ ^ 2`. -/
theorem eq5 : 1 + Real.goldenRatio = Real.goldenRatio ^ 2 := by
  rw [Real.goldenRatio_sq]; ring

/-- Eq. (3) of Section 1.2.1: for `n ≥ 1`, the Fibonacci number `F_n` is at most `φ ^ (n - 1)`. The subtraction in the exponent does not truncate because `n ≥ 1`. -/
theorem eq3 (n : ℕ) (hn : 1 ≤ n) : (Nat.fib n : ℝ) ≤ Real.goldenRatio ^ (n - 1) := by
  have key : ∀ m : ℕ, (Nat.fib (m + 1) : ℝ) ≤ Real.goldenRatio ^ m ∧
      (Nat.fib (m + 2) : ℝ) ≤ Real.goldenRatio ^ (m + 1) := by
    intro m
    induction m with
    | zero => 
      have := Real.one_lt_goldenRatio
      norm_num
      linarith
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have e : (Nat.fib (m + 1 + 2) : ℝ) = Nat.fib (m + 1) + Nat.fib (m + 2) := by
        rw [show m + 1 + 2 = (m + 1) + 2 from rfl, Nat.fib_add_two]; push_cast; ring
      rw [e]
      have : Real.goldenRatio ^ (m + 1 + 1) = Real.goldenRatio ^ m * (1 + Real.goldenRatio) := by
        rw [eq5]; ring
      rw [this]
      obtain ⟨i1, i2⟩ := ih
      rw [pow_succ] at i2
      nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using (key m).1

/-- The principle of induction of Section 1.2.1: if `P 1` holds, and `P (n + 1)` follows from `P 1` up to `P n` for each `n ≥ 1`, then `P n` holds for all `n ≥ 1`. -/
theorem principleOfInduction (P : ℕ → Prop) (ha : P 1)
    (hb : ∀ n, 1 ≤ n → (∀ k, 1 ≤ k → k ≤ n → P k) → P (n + 1)) : ∀ n, 1 ≤ n → P n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      exact ha
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hb m (by omega) fun k hk hkm => ih k (by omega) hk

/-- The induction of Section 1.2.1 with no separate base case: if `P n` follows from `P k` for all `1 ≤ k < n`, then `P n` holds for all `n ≥ 1`. -/
theorem inductionFromOne (P : ℕ → Prop)
    (h : ∀ n, 1 ≤ n → (∀ k, 1 ≤ k → k < n → P k) → P n) : ∀ n, 1 ≤ n → P n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih => exact h n hn fun k hk hkn => ih k hkn hk

/-- A well-ordering of a set, as defined in the exercises of Section 1.2.1: the relation is transitive, any two elements satisfy exactly one of `x < y`, `x = y`, `y < x`, and every nonempty subset has a least element. -/
def WellOrdering {S : Type*} (r : S → S → Prop) : Prop :=
  (∀ x y z, r x y → r y z → r x z) ∧
  (∀ x y, (r x y ∧ x ≠ y ∧ ¬ r y x) ∨ (¬ r x y ∧ x = y ∧ ¬ r y x) ∨ (¬ r x y ∧ x ≠ y ∧ r y x)) ∧
  (∀ A : Set S, A.Nonempty → ∃ x ∈ A, ∀ y ∈ A, r x y ∨ x = y)

/-- The positive integers are well-ordered by `<`. -/
theorem wellOrdering_posInt : WellOrdering (fun x y : {n : ℕ // 1 ≤ n} => x < y) := by
  refine ⟨fun x y z => lt_trans, fun x y => ?_, fun A hA => ?_⟩
  · rcases lt_trichotomy x y with h | h | h
    · exact Or.inl ⟨h, h.ne, h.not_gt⟩
    · exact Or.inr (Or.inl ⟨by simp [h], h, by simp [h]⟩)
    · exact Or.inr (Or.inr ⟨h.not_gt, h.ne', h⟩)
  · obtain ⟨a, ha, hmin⟩ := wellFounded_lt.has_min A hA
    exact ⟨a, ha, fun y hy => (not_lt.mp (hmin y hy)).lt_or_eq⟩

/-- Induction over a well-ordered set, the generalization promised in Section 1.2.1: if `P x` follows from `P y` for all `y` before `x`, then `P x` holds for every `x`. -/
theorem wellOrdering_induction {S : Type*} {r : S → S → Prop} (hw : WellOrdering r)
    (P : S → Prop) (step : ∀ x, (∀ y, r y x → P y) → P x) : ∀ x, P x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x0, hx0⟩ := hcon
  obtain ⟨a, ha, hmin⟩ := hw.2.2 {x | ¬ P x} ⟨x0, hx0⟩
  have asymm : ∀ x y, r x y → ¬ r y x := by
    intro x y hxy hyx
    rcases hw.2.1 x y with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h hyx
    · exact h hxy
    · exact h hxy
  apply ha
  refine step a fun y hy => ?_
  by_contra hPy
  rcases hmin y hPy with h | h
  · exact asymm _ _ hy h
  · subst h; exact asymm _ _ hy hy

end TAOCP.S1_2_1
