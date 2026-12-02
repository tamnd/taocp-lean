/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.6.3: evaluation of powers

This file defines the number `ν n` of one bits of `n` and the right-to-left binary method
(Algorithm A) on any monoid, with an exact count of the multiplications it uses: `λ n + ν n - 1`
for the power `x ^ n`. It defines addition chains (ascending, as in the book), the shortest
length `ell n`, and the binary chain of `n`. It proves the lower bound `⌈lg n⌉ ≤ ell n`, the
upper bound `ell n ≤ λ n + ν n - 1`, and `ell (2 ^ A) = A`. A table of `ell n` for `n ≤ 32` is
proved by exhaustive search over all chains of at most seven steps, with `decide +kernel` (the
kernel evaluates the search, and no compiled code is trusted).

Left out: the power tree, the `m`-ary and factor methods, star chains, and the asymptotic theorems
on `ell n`.
-/

namespace TAOCP.S4_6_3

/-! ### The number of one bits -/

/-- The number of ones in the binary representation of `n`. -/
def nu (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem nu_zero : nu 0 = 0 := by simp [nu]

theorem nu_one : nu 1 = 1 := by simp [nu]

/-- The recurrence of `ν`: the last bit plus the bits of `n / 2`. -/
theorem nu_eq (n : ℕ) (hn : 0 < n) : nu n = n % 2 + nu (n / 2) := by
  unfold nu
  rw [Nat.digits_def' (by norm_num) hn]
  simp

/-- `ν (2 m + 1) = ν m + 1`. -/
theorem nu_two_mul_add_one (m : ℕ) : nu (2 * m + 1) = nu m + 1 := by
  have h := nu_eq (2 * m + 1) (by omega)
  rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega] at h
  omega

/-- `ν (2 m) = ν m`. -/
theorem nu_two_mul (m : ℕ) : nu (2 * m) = nu m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [nu_zero]
  · have h := nu_eq (2 * m) (by omega)
    rw [show (2 * m) % 2 = 0 by omega, show (2 * m) / 2 = m by omega] at h
    omega

/-- A positive number has at least one one bit. -/
theorem nu_pos (n : ℕ) (hn : 0 < n) : 0 < nu n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [nu_eq n hn]
    by_cases h : n % 2 = 1
    · omega
    · have := ih (n / 2) (by omega) (by omega)
      omega

/-- A power of two has one bit. -/
theorem nu_pow (A : ℕ) : nu (2 ^ A) = 1 := by
  induction A with
  | zero => simpa using nu_one
  | succ A ih => rw [pow_succ', nu_two_mul, ih]

/-- `2 ^ k - 1` has `k` one bits. The subtraction does not truncate since `1 ≤ 2 ^ k`. -/
theorem nu_pow_sub_one (k : ℕ) : nu (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [nu_zero]
  | succ k ih =>
    have h : 0 < 2 ^ k := by positivity
    rw [show 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 by rw [pow_succ]; omega,
      nu_two_mul_add_one, ih]

/-! ### The right-to-left binary method -/

/-- Algorithm A on a monoid. The state is the counter `N`, the partial product `Y` (`none` before
the first multiplication, so that no multiplication by `1` is paid for) and the square `Z`. The
result is the final `Y`, the final `Z` and the number of multiplications. The last squaring is
not done. -/
def algA {M : Type*} [Monoid M] : ℕ → Option M → M → Option M × M × ℕ
  | 0, y, z => (y, z, 0)
  | N + 1, y, z =>
    let s : Option M × ℕ :=
      if (N + 1) % 2 = 1 then
        match y with
        | none => (some z, 0)
        | some w => (some (w * z), 1)
      else (y, 0)
    if h : (N + 1) / 2 = 0 then (s.1, z, s.2)
    else
      let r := algA ((N + 1) / 2) s.1 (z * z)
      (r.1, r.2.1, s.2 + r.2.2 + 1)
termination_by N => N
decreasing_by omega

/-- The invariant of Algorithm A: the value of `Y`, the final `Z`, and the count. -/
theorem algA_spec {M : Type*} [Monoid M] (N : ℕ) (hN : 0 < N) (y : Option M) (z : M) :
    (algA N y z).1 = some (y.getD 1 * z ^ N) ∧
    (algA N y z).2.1 = z ^ (2 ^ Nat.log 2 N) ∧
    (algA N y z).2.2 + (if y.isNone then 1 else 0) = Nat.log 2 N + nu N := by
  induction N using Nat.strong_induction_on generalizing y z with
  | _ N ih =>
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [algA.eq_def]
    dsimp only
    by_cases hh : (n + 1) / 2 = 0
    · have hn : n = 0 := by omega
      subst hn
      rcases y with _ | w <;> simp [nu_one]
    · have hm0 : 0 < (n + 1) / 2 := by omega
      have hlog : Nat.log 2 (n + 1) = Nat.log 2 ((n + 1) / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) (by omega)
      have hnu := nu_eq (n + 1) (by omega)
      have hz : ∀ k : ℕ, (z * z) ^ k = z ^ (2 * k) := fun k => by rw [← sq, ← pow_mul]
      have hpow : z ^ (2 ^ Nat.log 2 (n + 1)) = (z * z) ^ (2 ^ Nat.log 2 ((n + 1) / 2)) := by
        rw [hz, hlog, pow_succ']
      rcases Nat.mod_two_eq_zero_or_one (n + 1) with he | ho
      · have hN : n + 1 = 2 * ((n + 1) / 2) := by omega
        obtain ⟨h1, h2, h3⟩ := ih ((n + 1) / 2) (by omega) hm0 y (z * z)
        have h0 : ¬ ((0 : ℕ) = 1) := by omega
        simp only [he, dif_neg hh, h0, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · simp only [h1, hz]
          rw [← hN]
        · rw [hpow]; exact h2
        · rcases y with _ | w <;> simp at h3 ⊢ <;> omega
      · have hN : n + 1 = 2 * ((n + 1) / 2) + 1 := by omega
        rcases y with _ | w
        · obtain ⟨h1, h2, h3⟩ := ih ((n + 1) / 2) (by omega) hm0 (some z) (z * z)
          simp only [ho, dif_neg hh, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · simp only [h1, hz]
            simp only [Option.getD_some, Option.getD_none]
            rw [one_mul, ← pow_succ', ← hN]
          · rw [hpow]; exact h2
          · simp at h3 ⊢; omega
        · obtain ⟨h1, h2, h3⟩ := ih ((n + 1) / 2) (by omega) hm0 (some (w * z)) (z * z)
          simp only [ho, dif_neg hh, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · simp only [h1, hz]
            simp only [Option.getD_some]
            rw [mul_assoc, ← pow_succ', ← hN]
          · rw [hpow]; exact h2
          · simp at h3 ⊢; omega

/-- The binary method computes `x ^ n` (the final `Y`). -/
theorem algA_pow {M : Type*} [Monoid M] (x : M) (n : ℕ) (hn : 0 < n) :
    (algA n none x).1 = some (x ^ n) := by
  simpa using (algA_spec n hn none x).1

/-- The binary method uses exactly `λ n + ν n - 1` multiplications. The count is stated as
`count + 1 = λ n + ν n`, so that no subtraction occurs. -/
theorem algA_count {M : Type*} [Monoid M] (x : M) (n : ℕ) (hn : 0 < n) :
    (algA n none x).2.2 + 1 = Nat.log 2 n + nu n := by
  simpa using (algA_spec n hn none x).2.2

/-- At the end of Algorithm A the register `Z` holds `x ^ (2 ^ λ n)`. -/
theorem algA_final_z {M : Type*} [Monoid M] (x : M) (n : ℕ) (hn : 0 < n) :
    (algA n none x).2.1 = x ^ (2 ^ Nat.log 2 n) :=
  (algA_spec n hn none x).2.1

/-! ### Addition chains -/

/-- An addition chain, listed with the newest element first. The last element of the list is
`1`, each element is larger than the next one, and each element other than `1` is a sum of two
elements (equal or not) that come after it in the list. This is the ascending chain
`1 = a₀ < a₁ < ⋯ < a_r` of the book, read backwards. -/
def IsAddChain : List ℕ → Prop
  | [] => False
  | [a] => a = 1
  | a :: h :: t => h < a ∧ (∃ x ∈ h :: t, ∃ y ∈ h :: t, a = x + y) ∧ IsAddChain (h :: t)

/-- There is a chain with `r` steps (so `r + 1` elements) ending at `n`. -/
def HasChain (n r : ℕ) : Prop :=
  ∃ l : List ℕ, IsAddChain l ∧ l.head? = some n ∧ l.length = r + 1

/-- The length `l(n)` of a shortest addition chain for `n`. -/
noncomputable def ell (n : ℕ) : ℕ := sInf {r | HasChain n r}

theorem IsAddChain.one_mem : ∀ {l : List ℕ}, IsAddChain l → 1 ∈ l
  | [], h => absurd h (by simp [IsAddChain])
  | [a], h => by simp [IsAddChain] at h; simp [h]
  | a :: b :: t, h => List.mem_cons_of_mem _ (IsAddChain.one_mem h.2.2)

/-- Every element of a chain with `r + 1` elements is at most `2 ^ r`. -/
theorem IsAddChain.le_pow : ∀ {l : List ℕ}, IsAddChain l → ∀ a ∈ l, a ≤ 2 ^ (l.length - 1)
  | [], h, _, _ => absurd h (by simp [IsAddChain])
  | [a], h, b, hb => by
    simp [IsAddChain] at h
    simp at hb
    simp [h, hb]
  | a :: b :: t, h, c, hc => by
    have ih := IsAddChain.le_pow h.2.2
    have hlen : (a :: b :: t).length - 1 = (b :: t).length - 1 + 1 := by simp
    rw [hlen, pow_succ]
    rcases List.mem_cons.1 hc with rfl | hc
    · obtain ⟨x, hx, y, hy, rfl⟩ := h.2.1
      have := ih x hx
      have := ih y hy
      omega
    · have := ih c hc
      omega

theorem HasChain.le_pow {n r : ℕ} (h : HasChain n r) : n ≤ 2 ^ r := by
  obtain ⟨l, hl, hh, hlen⟩ := h
  have := hl.le_pow n (by cases l <;> simp_all)
  simpa [hlen] using this

/-- Append the double of the last element. -/
theorem isAddChain_double {m : ℕ} {t : List ℕ} (hm : 0 < m) (h : IsAddChain (m :: t)) :
    IsAddChain ((m + m) :: m :: t) :=
  ⟨by omega, ⟨m, List.mem_cons_self, m, List.mem_cons_self, rfl⟩, h⟩

/-- Append the successor of the last element. -/
theorem isAddChain_succ {m : ℕ} {t : List ℕ} (h : IsAddChain (m :: t)) :
    IsAddChain ((m + 1) :: m :: t) :=
  ⟨by omega, ⟨m, List.mem_cons_self, 1, h.one_mem, rfl⟩, h⟩

/-- The binary addition chain of `n`, newest element first: the chain of `n / 2`, then `n` if `n`
is even, and `n - 1` and `n` if `n` is odd. -/
def binChain : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 =>
    if (n + 2) % 2 = 0 then (n + 2) :: binChain ((n + 2) / 2)
    else (n + 2) :: (n + 1) :: binChain ((n + 2) / 2)
decreasing_by all_goals omega

/-- The binary chain is an addition chain ending at `n`, with `λ n + ν n` elements. -/
theorem binChain_spec (n : ℕ) (hn : 0 < n) :
    IsAddChain (binChain n) ∧ (binChain n).head? = some n ∧
      (binChain n).length = Nat.log 2 n + nu n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · obtain rfl : n = 1 := by omega
      simp [binChain, IsAddChain, nu_one]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hm0 : 0 < (k + 2) / 2 := by omega
      obtain ⟨hc, hh, hl⟩ := ih ((k + 2) / 2) (by omega) hm0
      obtain ⟨t, ht⟩ : ∃ t, binChain ((k + 2) / 2) = (k + 2) / 2 :: t := by
        cases hb : binChain ((k + 2) / 2) with
        | nil => rw [hb] at hh; simp at hh
        | cons a t =>
          rw [hb] at hh
          simp only [List.head?_cons, Option.some.injEq] at hh
          exact ⟨t, by rw [hh]⟩
      have hlog : Nat.log 2 (k + 2) = Nat.log 2 ((k + 2) / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) (by omega)
      have hnu := nu_eq (k + 2) (by omega)
      rw [ht] at hc hl
      rw [binChain]
      by_cases he : (k + 2) % 2 = 0
      · simp only [he, if_true, ht]
        refine ⟨?_, by simp, ?_⟩
        · have := isAddChain_double hm0 hc
          rwa [show (k + 2) / 2 + (k + 2) / 2 = k + 2 by omega] at this
        · simp only [List.length_cons] at hl ⊢
          omega
      · simp only [he, if_false, ht]
        refine ⟨?_, by simp, ?_⟩
        · have h1 := isAddChain_double hm0 hc
          rw [show (k + 2) / 2 + (k + 2) / 2 = k + 1 by omega] at h1
          have := isAddChain_succ h1
          rwa [show k + 1 + 1 = k + 2 by omega] at this
        · simp only [List.length_cons] at hl ⊢
          omega

theorem hasChain_binChain (n : ℕ) (hn : 0 < n) :
    HasChain n (Nat.log 2 n + nu n - 1) := by
  obtain ⟨h1, h2, h3⟩ := binChain_spec n hn
  have := nu_pos n hn
  exact ⟨binChain n, h1, h2, by omega⟩

/-- `l(n) ≤ λ n + ν n - 1`, stated as `l(n) + 1 ≤ λ n + ν n` so that no subtraction occurs. -/
theorem ell_le (n : ℕ) (hn : 0 < n) : ell n + 1 ≤ Nat.log 2 n + nu n := by
  have h := Nat.sInf_le (s := {r | HasChain n r}) (hasChain_binChain n hn)
  have := nu_pos n hn
  unfold ell
  omega

theorem hasChain_ell (n : ℕ) (hn : 0 < n) : HasChain n (ell n) :=
  Nat.sInf_mem (s := {r | HasChain n r}) ⟨_, hasChain_binChain n hn⟩

/-- The lower bound `⌈lg n⌉ ≤ l(n)`. -/
theorem clog_le_ell (n : ℕ) (hn : 0 < n) : Nat.clog 2 n ≤ ell n :=
  Nat.clog_le_of_le_pow (hasChain_ell n hn).le_pow

/-- `l(2 ^ A) = A`. -/
theorem ell_two_pow (A : ℕ) : ell (2 ^ A) = A := by
  have hn : 0 < 2 ^ A := by positivity
  have h1 := ell_le (2 ^ A) hn
  have h2 := clog_le_ell (2 ^ A) hn
  rw [Nat.log_pow (by norm_num), nu_pow] at h1
  rw [Nat.clog_pow _ _ (by norm_num)] at h2
  omega

theorem ell_one : ell 1 = 0 := by simpa using ell_two_pow 0

/-! ### Small values by exhaustive search -/

/-- The new values a chain with newest element `l.head` may take. -/
def cands (l : List ℕ) : List ℕ :=
  match l with
  | [] => []
  | h :: _ => ((l.flatMap fun x => l.map (x + ·)).filter (h < ·)).dedup

/-- All addition chains with `r` steps. -/
def chains : ℕ → List (List ℕ)
  | 0 => [[1]]
  | r + 1 => (chains r).flatMap fun l => (cands l).map (· :: l)

theorem mem_chains {r : ℕ} {l : List ℕ} : l ∈ chains r ↔ IsAddChain l ∧ l.length = r + 1 := by
  induction r generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp [chains, IsAddChain]
    · simp [chains, IsAddChain]
    · simp [chains]
  | succ r ih =>
    rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp [chains, IsAddChain]
    · simp [chains, IsAddChain, cands]
    · simp only [chains, List.mem_flatMap, List.mem_map, List.cons.injEq, IsAddChain,
        List.length_cons, add_left_inj]
      constructor
      · rintro ⟨l', hl', c, hc, rfl, rfl⟩
        obtain ⟨hch, hlen⟩ := ih.1 hl'
        simp only [cands, List.mem_dedup, List.mem_filter, List.mem_flatMap,
          List.mem_map, decide_eq_true_eq] at hc
        obtain ⟨⟨x, hx, y, hy, rfl⟩, hlt⟩ := hc
        exact ⟨⟨hlt, ⟨x, hx, y, hy, rfl⟩, hch⟩, by simpa using hlen⟩
      · rintro ⟨⟨hlt, ⟨x, hx, y, hy, hxy⟩, hch⟩, hlen⟩
        refine ⟨b :: t, ih.2 ⟨hch, by simpa using hlen⟩, a, ?_, rfl, rfl⟩
        simp only [cands, List.mem_dedup, List.mem_filter, List.mem_flatMap,
          List.mem_map, decide_eq_true_eq]
        exact ⟨⟨x, hx, y, hy, hxy.symm⟩, hlt⟩

/-- Whether some chain with `r` steps ends at `n`. -/
def reachable (n r : ℕ) : Bool := (chains r).any fun l => l.head? == some n

theorem reachable_iff (n r : ℕ) : reachable n r = true ↔ HasChain n r := by
  simp only [reachable, List.any_eq_true, mem_chains, beq_iff_eq]
  constructor
  · rintro ⟨l, ⟨hc, hl⟩, hh⟩
    exact ⟨l, hc, hh, hl⟩
  · rintro ⟨l, hc, hh, hl⟩
    exact ⟨l, ⟨hc, hl⟩, hh⟩

/-- The check that `r` is the least number of steps for `n`. -/
def okAt (n r : ℕ) : Bool := reachable n r && (List.range r).all fun s => !reachable n s

theorem ell_eq_of_okAt {n r : ℕ} (h : okAt n r = true) : ell n = r := by
  simp only [okAt, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have hr := (reachable_iff n r).1 h1
  apply le_antisymm (Nat.sInf_le (s := {r | HasChain n r}) hr)
  by_contra hlt
  have hlt : ell n < r := lt_of_not_ge hlt
  have hm : HasChain n (ell n) := Nat.sInf_mem (s := {r | HasChain n r}) ⟨r, hr⟩
  have h3 := (reachable_iff n (ell n)).2 hm
  rw [h2 (ell n) hlt] at h3
  exact Bool.false_ne_true h3

/-- The values of `l(n)` for `n = 1, …, 32`. -/
def ellTable : List ℕ :=
  [0, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 5, 4, 5, 5, 6, 5, 6, 6, 6, 5, 6, 6, 6, 6, 7, 6, 7, 5]

theorem ellTable_ok :
    (List.range ellTable.length).all (fun i => okAt (i + 1) (ellTable.getD i 0)) = true := by
  decide +kernel

/-- The values of `l(n)` for `1 ≤ n ≤ 32`, from the table. -/
theorem ell_table (i : ℕ) (hi : i < ellTable.length) : ell (i + 1) = ellTable.getD i 0 := by
  have := ellTable_ok
  rw [List.all_eq_true] at this
  exact ell_eq_of_okAt (this i (List.mem_range.2 hi))

theorem ell_31 : ell 31 = 7 := ell_table 30 (by decide)

/-! ### Addition-subtraction chains -/

/-- An addition-subtraction chain, newest element first: each element other than the last `1`
is a sum or a difference of two later elements. -/
def IsAddSubChain : List ℤ → Prop
  | [] => False
  | [a] => a = 1
  | a :: h :: t => (∃ x ∈ h :: t, ∃ y ∈ h :: t, a = x + y ∨ a = x - y) ∧ IsAddSubChain (h :: t)

end TAOCP.S4_6_3
