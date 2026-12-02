/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.3.1: the classical algorithms

A number is a list of radix-`b` digits, least significant digit first, and `val b` is its value in
`ℕ`. This file defines the carry loop of addition (Algorithm A), the borrow loop of subtraction
(Algorithm S), the multiply-and-add rows of multiplication (Algorithm M) and a few variants (mixed
radix, column addition, comparison, short division). Each is a recursive function on digit lists
that follows the loop of the algorithm. Each is proved to produce the digits of the right number.

The bound on the trial quotient of long division (Theorem A and Theorem B of the section) is
proved over `ℤ`, for a dividend and a divisor given by their leading digits and a tail of `k` digits.

Left out: the machine programs, the running times, the normalization and add-back steps of
Algorithm D as a whole, and the exercises on left-to-right addition.
-/

namespace TAOCP.S4_3_1

/-! ### Digit lists -/

/-- The value of a list of radix-`b` digits, least significant digit first. -/
def val (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + b * val b ds

/-- Every entry of the list is a radix-`b` digit. -/
def Digits (b : ℕ) (l : List ℕ) : Prop := ∀ d ∈ l, d < b

@[simp] theorem val_nil (b : ℕ) : val b [] = 0 := rfl

@[simp] theorem val_cons (b d : ℕ) (ds : List ℕ) : val b (d :: ds) = d + b * val b ds := rfl

@[simp] theorem digits_nil (b : ℕ) : Digits b [] := by simp [Digits]

theorem digits_cons {b d : ℕ} {ds : List ℕ} : Digits b (d :: ds) ↔ d < b ∧ Digits b ds := by
  simp [Digits]

/-- A list of `n` digits has a value below `b ^ n`. -/
theorem val_lt (b : ℕ) : ∀ l : List ℕ, Digits b l → val b l < b ^ l.length
  | [], _ => by simp
  | d :: ds, h => by
    rw [digits_cons] at h
    have ih := val_lt b ds h.2
    simp only [val_cons, List.length_cons, pow_succ]
    nlinarith [h.1]

/-- The value of `n` zero digits is `0`. -/
theorem val_replicate_zero (b n : ℕ) : val b (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem digits_replicate_zero {b : ℕ} (hb : 0 < b) (n : ℕ) : Digits b (List.replicate n 0) := by
  intro d hd
  rw [List.eq_of_mem_replicate hd]
  exact hb

/-! ### Algorithm A: addition with carry -/

/-- The carry loop of addition. The carry `k` goes in, the digits of the sum and the final carry
come out. The sum digit at a position is `(u + v + k) mod b` and the new carry is
`(u + v + k) / b`. -/
def addLoop (b : ℕ) : ℕ → List ℕ → List ℕ → List ℕ × ℕ
  | k, u :: us, v :: vs =>
    ((u + v + k) % b :: (addLoop b ((u + v + k) / b) us vs).1, (addLoop b ((u + v + k) / b) us vs).2)
  | k, _, _ => ([], k)

/-- Algorithm A: add two numbers of the same length, starting with carry `0`. -/
def addDigits (b : ℕ) (u v : List ℕ) : List ℕ × ℕ := addLoop b 0 u v

/-- The loop of Algorithm A keeps the digits in range and the carry in `{0, 1}`, and the digits
with the final carry have the value of `u + v + k`. -/
theorem addLoop_spec {b : ℕ} (hb : 2 ≤ b) :
    ∀ (u v : List ℕ) (k : ℕ), u.length = v.length → Digits b u → Digits b v → k ≤ 1 →
      (addLoop b k u v).1.length = u.length ∧ Digits b (addLoop b k u v).1 ∧
        (addLoop b k u v).2 ≤ 1 ∧
        val b (addLoop b k u v).1 + b ^ u.length * (addLoop b k u v).2 = val b u + val b v + k
  | [], v, k, hl, _, _, hk => by
    have : v = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst this
    simp [addLoop, hk]
  | u :: us, [], k, hl, _, _, _ => by simp at hl
  | u :: us, v :: vs, k, hl, hu, hv, hk => by
    rw [digits_cons] at hu hv
    have hl' : us.length = vs.length := by simpa using hl
    have hlt : u + v + k < b * 2 := by omega
    have hk' : (u + v + k) / b ≤ 1 := by
      have := Nat.div_lt_of_lt_mul hlt
      omega
    obtain ⟨h1, h2, h3, h4⟩ := addLoop_spec hb us vs ((u + v + k) / b) hl' hu.2 hv.2 hk'
    have hmod : (u + v + k) % b < b := Nat.mod_lt _ (by omega)
    have hdm := Nat.mod_add_div (u + v + k) b
    simp only [addLoop, List.length_cons, val_cons, pow_succ]
    refine ⟨by omega, ?_, h3, ?_⟩
    · rw [digits_cons]
      exact ⟨hmod, h2⟩
    · have := congrArg (b * ·) h4
      nlinarith [this, hdm]

/-- Algorithm A: the digits `w` and the carry `c` satisfy `w + b ^ n * c = u + v`, the carry is `0`
or `1`, and `w` has `n` digits. -/
theorem addDigits_spec {b : ℕ} (hb : 2 ≤ b) {u v : List ℕ} (hl : u.length = v.length)
    (hu : Digits b u) (hv : Digits b v) :
    (addDigits b u v).1.length = u.length ∧ Digits b (addDigits b u v).1 ∧
      (addDigits b u v).2 ≤ 1 ∧
      val b (addDigits b u v).1 + b ^ u.length * (addDigits b u v).2 = val b u + val b v := by
  have := addLoop_spec hb u v 0 hl hu hv (by omega)
  simpa [addDigits] using this

/-! ### Mixed radix addition (exercise 9) -/

/-- The value of a list of digits in the mixed radix system whose bases, from the right, are `bs`. -/
def valMixed : List ℕ → List ℕ → ℕ
  | b :: bs, d :: ds => d + b * valMixed bs ds
  | _, _ => 0

/-- The carry loop of addition in a mixed radix system: the base `b_j` replaces `b` at position `j`. -/
def addMixed : ℕ → List ℕ → List ℕ → List ℕ → List ℕ × ℕ
  | k, b :: bs, u :: us, v :: vs =>
    ((u + v + k) % b :: (addMixed ((u + v + k) / b) bs us vs).1,
      (addMixed ((u + v + k) / b) bs us vs).2)
  | k, _, _, _ => ([], k)

/-- Addition in a mixed radix system: the digits and the final carry, which is `0` or `1`, have the
value of `u + v + k`, where the carry is counted with the weight `b_0 b_1 ... b_(n-1)`. -/
theorem addMixed_spec :
    ∀ (bs u v : List ℕ) (k : ℕ), u.length = bs.length → v.length = bs.length →
      List.Forall₂ (fun d b => d < b) u bs → List.Forall₂ (fun d b => d < b) v bs → k ≤ 1 →
      (addMixed k bs u v).1.length = bs.length ∧
        List.Forall₂ (fun d b => d < b) (addMixed k bs u v).1 bs ∧ (addMixed k bs u v).2 ≤ 1 ∧
        valMixed bs (addMixed k bs u v).1 + bs.prod * (addMixed k bs u v).2 =
          valMixed bs u + valMixed bs v + k
  | [], u, v, k, hu, hv, _, _, hk => by
    have h1 : u = [] := List.length_eq_zero_iff.mp (by simpa using hu)
    have h2 : v = [] := List.length_eq_zero_iff.mp (by simpa using hv)
    subst h1 h2
    simp [addMixed, valMixed, hk]
  | b :: bs, [], v, k, hu, _, _, _, _ => by simp at hu
  | b :: bs, u :: us, [], k, _, hv, _, _, _ => by simp at hv
  | b :: bs, u :: us, v :: vs, k, hu, hv, hfu, hfv, hk => by
    rw [List.forall₂_cons] at hfu hfv
    have hu' : us.length = bs.length := by simpa using hu
    have hv' : vs.length = bs.length := by simpa using hv
    have hlt : u + v + k < b * 2 := by omega
    have hk' : (u + v + k) / b ≤ 1 := by
      have := Nat.div_lt_of_lt_mul hlt
      omega
    obtain ⟨h1, h2, h3, h4⟩ := addMixed_spec bs us vs ((u + v + k) / b) hu' hv' hfu.2 hfv.2 hk'
    have hmod : (u + v + k) % b < b := Nat.mod_lt _ (by omega)
    have hdm := Nat.mod_add_div (u + v + k) b
    simp only [addMixed, List.length_cons, valMixed, List.prod_cons]
    refine ⟨by omega, ?_, h3, ?_⟩
    · rw [List.forall₂_cons]
      exact ⟨hmod, h2⟩
    · have := congrArg (b * ·) h4
      nlinarith [this, hdm]

/-! ### Column addition (exercise 2) -/

theorem val_head_tail (b : ℕ) (u : List ℕ) : val b u = u.headD 0 + b * val b u.tail := by
  cases u <;> simp

theorem sum_val_split (b : ℕ) (us : List (List ℕ)) :
    (us.map (val b)).sum =
      (us.map (fun u => u.headD 0)).sum + b * ((us.map List.tail).map (val b)).sum := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons]
    have := val_head_tail b u
    nlinarith [this, ih]

/-- Column addition: the numbers `us`, each with `n` digits, are added column by column. The carry
`k` goes in and the digits of the sum and the final carry come out. -/
def colAdd (b : ℕ) : ℕ → ℕ → List (List ℕ) → List ℕ × ℕ
  | 0, k, _ => ([], k)
  | n + 1, k, us =>
    ((k + (us.map (fun u => u.headD 0)).sum) % b ::
        (colAdd b n ((k + (us.map (fun u => u.headD 0)).sum) / b) (us.map List.tail)).1,
      (colAdd b n ((k + (us.map (fun u => u.headD 0)).sum) / b) (us.map List.tail)).2)

/-- Column addition of `m` numbers with `n` digits each, `0 < m ≤ b`: the digits with the final
carry have the value of the sum, and the final carry is below `m`, so it is a single digit. -/
theorem colAdd_spec {b : ℕ} (hb : 0 < b) :
    ∀ (n : ℕ) (us : List (List ℕ)) (k : ℕ), 0 < us.length → (∀ u ∈ us, u.length = n) →
      (∀ u ∈ us, Digits b u) → k < us.length →
      (colAdd b n k us).1.length = n ∧ Digits b (colAdd b n k us).1 ∧
        (colAdd b n k us).2 < us.length ∧
        val b (colAdd b n k us).1 + b ^ n * (colAdd b n k us).2 = (us.map (val b)).sum + k
  | 0, us, k, _, hl, _, hk => by
    have : ∀ u ∈ us, val b u = 0 := by
      intro u hu
      have := hl u hu
      rw [List.length_eq_zero_iff.mp this]
      rfl
    have hs : (us.map (val b)).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact this u hu
    simp [colAdd, hs, hk]
  | n + 1, us, k, hm, hl, hd, hk => by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have hheads : ∀ x ∈ us.map (fun u => u.headD 0), x ≤ c := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      have h1 := hl u hu
      have h2 := hd u hu
      cases u with
      | nil => simp at h1
      | cons a as =>
        rw [digits_cons] at h2
        simp only [List.headD_cons]
        omega
    have hsum : (us.map (fun u => u.headD 0)).sum ≤ us.length * c := by
      have := List.sum_le_length_nsmul _ c hheads
      simpa using this
    have hlt : k + (us.map (fun u => u.headD 0)).sum < (c + 1) * us.length := by nlinarith
    have hk' : (k + (us.map (fun u => u.headD 0)).sum) / (c + 1) < us.length :=
      Nat.div_lt_of_lt_mul hlt
    have hl' : ∀ u ∈ us.map List.tail, u.length = n := by
      intro u hu
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      simp [hl u' hu']
    have hd' : ∀ u ∈ us.map List.tail, Digits (c + 1) u := by
      intro u hu
      obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
      intro x hx
      exact hd u' hu' x (List.mem_of_mem_tail hx)
    obtain ⟨h1, h2, h3, h4⟩ :=
      colAdd_spec hb n (us.map List.tail) ((k + (us.map (fun u => u.headD 0)).sum) / (c + 1))
        (by simpa using hm) hl' hd' (by simpa using hk')
    have hmod : (k + (us.map (fun u => u.headD 0)).sum) % (c + 1) < c + 1 := Nat.mod_lt _ hb
    have hdm := Nat.mod_add_div (k + (us.map (fun u => u.headD 0)).sum) (c + 1)
    have hs := sum_val_split (c + 1) us
    simp only [colAdd, List.length_cons, val_cons, pow_succ]
    refine ⟨by omega, ?_, by simpa using h3, ?_⟩
    · rw [digits_cons]
      exact ⟨hmod, h2⟩
    · have := congrArg ((c + 1) * ·) h4
      nlinarith [this, hdm, hs]

/-! ### Algorithm S: subtraction with borrow -/

/-- The borrow loop of subtraction. The carry `k` is `-1` or `0`. At each position the digit is
`(u - v + k) mod b` and the new carry is `⌊(u - v + k) / b⌋`, computed in `ℤ`. -/
def subLoop (b : ℕ) : ℤ → List ℕ → List ℕ → List ℕ × ℤ
  | k, u :: us, v :: vs =>
    (((u - v + k : ℤ) % b).toNat :: (subLoop b ((u - v + k : ℤ) / b) us vs).1,
      (subLoop b ((u - v + k : ℤ) / b) us vs).2)
  | k, _, _ => ([], k)

/-- Algorithm S: subtract `v` from `u`, both with `n` digits, starting with carry `0`. -/
def subDigits (b : ℕ) (u v : List ℕ) : List ℕ × ℤ := subLoop b 0 u v

/-- The loop of Algorithm S keeps the digits in range and the carry in `{-1, 0}`, and
`w = u - v + k - b ^ n * c` in `ℤ`. -/
theorem subLoop_spec {b : ℕ} (hb : 2 ≤ b) :
    ∀ (u v : List ℕ) (k : ℤ), u.length = v.length → Digits b u → Digits b v → -1 ≤ k → k ≤ 0 →
      (subLoop b k u v).1.length = u.length ∧ Digits b (subLoop b k u v).1 ∧
        -1 ≤ (subLoop b k u v).2 ∧ (subLoop b k u v).2 ≤ 0 ∧
        (val b (subLoop b k u v).1 : ℤ) =
          val b u - val b v + k - (b : ℤ) ^ u.length * (subLoop b k u v).2
  | [], v, k, hl, _, _, hk1, hk2 => by
    have : v = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst this
    simp [subLoop, hk1, hk2]
  | u :: us, [], k, hl, _, _, _, _ => by simp at hl
  | u :: us, v :: vs, k, hl, hu, hv, hk1, hk2 => by
    rw [digits_cons] at hu hv
    have hl' : us.length = vs.length := by simpa using hl
    have hbpos : (0 : ℤ) < b := by omega
    have hu1 : (u : ℤ) < b := by exact_mod_cast hu.1
    have hv1 : (v : ℤ) < b := by exact_mod_cast hv.1
    have hu0 : (0 : ℤ) ≤ u := by positivity
    have hv0 : (0 : ℤ) ≤ v := by positivity
    obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (u : ℤ) - v + k := ⟨_, rfl⟩
    have hq1 : -1 ≤ t / b := by
      rw [Int.le_ediv_iff_mul_le hbpos]
      omega
    have hq2 : t / b ≤ 0 := by
      have : t / b < 1 := by
        rw [Int.ediv_lt_iff_lt_mul hbpos]
        omega
      omega
    obtain ⟨h1, h2, h3, h4, h5⟩ := subLoop_spec hb us vs (t / b) hl' hu.2 hv.2 hq1 hq2
    have hm0 : 0 ≤ t % b := Int.emod_nonneg _ hbpos.ne'
    have hm1 : t % b < b := Int.emod_lt_of_pos _ hbpos
    have hdm := Int.emod_add_mul_ediv t b
    have hcast : (((t % b).toNat : ℕ) : ℤ) = t % b := Int.toNat_of_nonneg hm0
    simp only [subLoop, List.length_cons, val_cons, pow_succ]
    rw [← ht]
    refine ⟨by omega, ?_, h3, h4, ?_⟩
    · rw [digits_cons]
      refine ⟨by omega, h2⟩
    · push_cast
      rw [hcast]
      have := congrArg ((b : ℤ) * ·) h5
      nlinarith [this, hdm]

/-- Algorithm S is correct: if `v ≤ u`, the final borrow is `0` and the digits `w` satisfy
`w + v = u`. -/
theorem subDigits_spec {b : ℕ} (hb : 2 ≤ b) {u v : List ℕ} (hl : u.length = v.length)
    (hu : Digits b u) (hv : Digits b v) (hle : val b v ≤ val b u) :
    (subDigits b u v).1.length = u.length ∧ Digits b (subDigits b u v).1 ∧
      (subDigits b u v).2 = 0 ∧ val b (subDigits b u v).1 + val b v = val b u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := subLoop_spec hb u v 0 hl hu hv (by norm_num) le_rfl
  have hlt := val_lt b _ h2
  have hlt' : (val b (subLoop b 0 u v).1 : ℤ) < (b : ℤ) ^ u.length := by
    rw [h1] at hlt
    exact_mod_cast hlt
  have hle' : (val b v : ℤ) ≤ val b u := by exact_mod_cast hle
  have hpos : (0 : ℤ) < (b : ℤ) ^ u.length := by positivity
  have hc : (subLoop b 0 u v).2 = 0 := by
    by_contra hne
    have : (subLoop b 0 u v).2 = -1 := by omega
    rw [this] at h5
    have h0 : (0 : ℤ) ≤ (val b (subLoop b 0 u v).1 : ℤ) := by positivity
    nlinarith
  refine ⟨h1, h2, hc, ?_⟩
  rw [hc] at h5
  have : (val b (subDigits b u v).1 : ℤ) + val b v = val b u := by
    simp only [subDigits]
    linarith
  exact_mod_cast this

/-- Exercise 12: if the borrow of Algorithm S is not zero, subtracting the digits `w` from zero
and ignoring the final borrow gives the digits of `v - u`. -/
theorem subDigits_complement {b : ℕ} (hb : 2 ≤ b) {u v : List ℕ} (hl : u.length = v.length)
    (hu : Digits b u) (hv : Digits b v) (hne : (subDigits b u v).2 ≠ 0) :
    (val b (subDigits b (List.replicate u.length 0) (subDigits b u v).1).1 : ℤ) =
      val b v - val b u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := subLoop_spec hb u v 0 hl hu hv (by norm_num) le_rfl
  have hw := subLoop_spec hb (List.replicate u.length 0) (subLoop b 0 u v).1 0
    (by simp [h1]) (digits_replicate_zero (by omega) _) h2 (by norm_num) le_rfl
  obtain ⟨g1, g2, g3, g4, g5⟩ := hw
  have hlt := val_lt b _ g2
  have hlt' : (val b (subLoop b 0 (List.replicate u.length 0) (subLoop b 0 u v).1).1 : ℤ) <
      (b : ℤ) ^ u.length := by
    rw [g1] at hlt
    simp only [List.length_replicate] at hlt
    exact_mod_cast hlt
  have hv' := val_lt b _ hv
  have hv'' : (val b v : ℤ) < (b : ℤ) ^ u.length := by
    rw [hl]
    exact_mod_cast hv'
  have hc : (subLoop b 0 u v).2 = -1 := by
    simp only [subDigits] at hne
    omega
  rw [hc] at h5
  simp only [val_replicate_zero, List.length_replicate] at g5
  push_cast at g5 h5
  have h0 : (0 : ℤ) ≤ (val b (subLoop b 0 (List.replicate u.length 0) (subLoop b 0 u v).1).1 : ℤ) :=
    by positivity
  have hu0 : (0 : ℤ) ≤ val b u := by positivity
  have hpos : (0 : ℤ) < (b : ℤ) ^ u.length := by positivity
  have hc2 : (subLoop b 0 (List.replicate u.length 0) (subLoop b 0 u v).1).2 = -1 := by
    by_contra hne2
    have : (subLoop b 0 (List.replicate u.length 0) (subLoop b 0 u v).1).2 = 0 := by omega
    rw [this] at g5
    simp at g5
    nlinarith
  rw [hc2] at g5
  simp only [subDigits]
  nlinarith

/-! ### Algorithm M: multiplication -/

/-- One row of Algorithm M: add `u * v` to the digits `w` (the same length as `u`), with carry `k`,
and put the last carry above. The result has one more digit than `u`. -/
def rowAdd (b v : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | k, u :: us, w :: ws => (u * v + w + k) % b :: rowAdd b v ((u * v + w + k) / b) us ws
  | k, _, _ => [k]

/-- A row of Algorithm M adds `u * v` to `w` and the carry, and the result has digits in range. -/
theorem rowAdd_spec {b : ℕ} (hb : 0 < b) {v : ℕ} (hv : v < b) :
    ∀ (u w : List ℕ) (k : ℕ), u.length = w.length → Digits b u → Digits b w → k < b →
      (rowAdd b v k u w).length = u.length + 1 ∧ Digits b (rowAdd b v k u w) ∧
        val b (rowAdd b v k u w) = val b u * v + val b w + k
  | [], w, k, hl, _, _, hk => by
    have : w = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst this
    simp [rowAdd, digits_cons, hk]
  | u :: us, [], k, hl, _, _, _ => by simp at hl
  | u :: us, w :: ws, k, hl, hu, hw, hk => by
    rw [digits_cons] at hu hw
    have hl' : us.length = ws.length := by simpa using hl
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have hlt : u * v + w + k < (c + 1) * (c + 1) := by
      have hu' : u ≤ c := by omega
      have hv' : v ≤ c := by omega
      have hw' : w ≤ c := by omega
      have hk' : k ≤ c := by omega
      nlinarith [Nat.mul_le_mul hu' hv']
    have hk' : (u * v + w + k) / (c + 1) < c + 1 := Nat.div_lt_of_lt_mul hlt
    obtain ⟨h1, h2, h3⟩ := rowAdd_spec hb hv us ws ((u * v + w + k) / (c + 1)) hl' hu.2 hw.2 hk'
    have hmod : (u * v + w + k) % (c + 1) < c + 1 := Nat.mod_lt _ hb
    have hdm := Nat.mod_add_div (u * v + w + k) (c + 1)
    simp only [rowAdd, List.length_cons, val_cons]
    refine ⟨by omega, ?_, ?_⟩
    · rw [digits_cons]
      exact ⟨hmod, h2⟩
    · have := congrArg ((c + 1) * ·) h3
      nlinarith [this, hdm]

/-- The rows of Algorithm M for the digits of `v`, from the lowest. The list `init` holds the `m`
digits of `w` that the next row adds to. Each row fixes one digit of the product and passes on the
other `m` digits. -/
def mulFrom (b : ℕ) (u : List ℕ) : List ℕ → List ℕ → List ℕ
  | init, [] => init
  | init, v :: vs =>
    match rowAdd b v 0 u init with
    | [] => []
    | x :: r => x :: mulFrom b u r vs

/-- Algorithm M: the product of `u` (with `m` digits) and `v` (with `n` digits), as `m + n` digits.
The digits of `w` start at zero. -/
def mulDigits (b : ℕ) (u v : List ℕ) : List ℕ := mulFrom b u (List.replicate u.length 0) v

theorem mulFrom_spec {b : ℕ} (hb : 0 < b) (u : List ℕ) (hu : Digits b u) :
    ∀ (v init : List ℕ), init.length = u.length → Digits b v → Digits b init →
      (mulFrom b u init v).length = init.length + v.length ∧ Digits b (mulFrom b u init v) ∧
        val b (mulFrom b u init v) = val b u * val b v + val b init
  | [], init, _, _, hi => by simp [mulFrom, hi]
  | v :: vs, init, hl, hv, hi => by
    rw [digits_cons] at hv
    obtain ⟨h1, h2, h3⟩ := rowAdd_spec hb hv.1 u init 0 hl.symm hu hi hb
    simp only [mulFrom]
    cases hR : rowAdd b v 0 u init with
    | nil => rw [hR] at h1; simp at h1
    | cons x r =>
      rw [hR] at h1 h2 h3
      rw [digits_cons] at h2
      have hr : r.length = u.length := by
        simp at h1
        omega
      obtain ⟨g1, g2, g3⟩ := mulFrom_spec hb u hu vs r hr hv.2 h2.2
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_cons, g1]
        omega
      · rw [digits_cons]
        exact ⟨h2.1, g2⟩
      · simp only [val_cons] at h3 ⊢
        rw [g3]
        have := congrArg (b * ·) g3
        nlinarith [h3]

/-- Algorithm M is correct: the product has `m + n` digits, each in range, and its value is the
product of the values. -/
theorem mulDigits_spec {b : ℕ} (hb : 0 < b) {u v : List ℕ} (hu : Digits b u) (hv : Digits b v) :
    (mulDigits b u v).length = u.length + v.length ∧ Digits b (mulDigits b u v) ∧
      val b (mulDigits b u v) = val b u * val b v := by
  have := mulFrom_spec hb u hu v (List.replicate u.length 0) (by simp) hv
    (digits_replicate_zero hb _)
  simpa [mulDigits, val_replicate_zero] using this

/-! ### Comparison (exercise 11) -/

/-- Compare two digit lists of the same length from the most significant digit: the first
position, counted from the top, where the digits differ decides. -/
def cmpDigits : List ℕ → List ℕ → Ordering
  | u :: us, v :: vs =>
    match cmpDigits us vs with
    | .eq => compare u v
    | o => o
  | _, _ => .eq

/-- The comparison of digit lists agrees with the comparison of their values. -/
theorem cmpDigits_spec {b : ℕ} :
    ∀ (u v : List ℕ), u.length = v.length → Digits b u → Digits b v →
      cmpDigits u v = compare (val b u) (val b v)
  | [], v, hl, _, _ => by
    have : v = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst this
    simp [cmpDigits]
  | u :: us, [], hl, _, _ => by simp at hl
  | u :: us, v :: vs, hl, hu, hv => by
    rw [digits_cons] at hu hv
    have hl' : us.length = vs.length := by simpa using hl
    have ih := cmpDigits_spec us vs hl' hu.2 hv.2
    simp only [cmpDigits, ih, val_cons]
    rcases lt_trichotomy (val b us) (val b vs) with h | h | h
    · have h1 : u + b * val b us < v + b * val b vs := by
        have : b * (val b us + 1) ≤ b * val b vs := Nat.mul_le_mul_left _ h
        nlinarith [hu.1]
      simp only [compare_lt_iff_lt.2 h, compare_lt_iff_lt.2 h1]
    · rw [h]
      have hc : compare (val b vs) (val b vs) = Ordering.eq := compare_eq_iff_eq.2 rfl
      simp only [hc]
      rcases lt_trichotomy u v with h' | h' | h'
      · have h2 : u + b * val b vs < v + b * val b vs := by omega
        simp only [compare_lt_iff_lt.2 h', compare_lt_iff_lt.2 h2]
      · subst h'
        simp
      · have h2 : v + b * val b vs < u + b * val b vs := by omega
        simp only [compare_gt_iff_gt.2 h', compare_gt_iff_gt.2 h2]
    · have h1 : v + b * val b vs < u + b * val b us := by
        have : b * (val b vs + 1) ≤ b * val b us := Nat.mul_le_mul_left _ h
        nlinarith [hv.1]
      simp only [compare_gt_iff_gt.2 h, compare_gt_iff_gt.2 h1]

/-! ### Short division (exercise 16) -/

/-- Division of a digit list by a single number `v`, from the top digit down. The result is the
quotient digits and the remainder. -/
def divShort (b v : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | d :: ds =>
    (((divShort b v ds).2 * b + d) / v :: (divShort b v ds).1,
      ((divShort b v ds).2 * b + d) % v)

/-- Short division is correct: `u = q v + r` with `r < v`, and the quotient has the same number of
digits as `u`. -/
theorem divShort_spec {b v : ℕ} (hv : 0 < v) :
    ∀ u : List ℕ, Digits b u →
      (divShort b v u).1.length = u.length ∧ Digits b (divShort b v u).1 ∧
        (divShort b v u).2 < v ∧
        val b u = val b (divShort b v u).1 * v + (divShort b v u).2
  | [], _ => by simp [divShort, hv]
  | d :: ds, hd => by
    rw [digits_cons] at hd
    obtain ⟨h1, h2, h3, h4⟩ := divShort_spec (b := b) hv ds hd.2
    have hlt : (divShort b v ds).2 * b + d < v * b := by
      have : ((divShort b v ds).2 + 1) * b ≤ v * b := Nat.mul_le_mul_right _ h3
      nlinarith [hd.1]
    have hq : ((divShort b v ds).2 * b + d) / v < b := Nat.div_lt_of_lt_mul hlt
    have hdm := Nat.mod_add_div ((divShort b v ds).2 * b + d) v
    simp only [divShort, List.length_cons, val_cons]
    refine ⟨by omega, ?_, Nat.mod_lt _ hv, ?_⟩
    · rw [digits_cons]
      exact ⟨hq, h2⟩
    · have := congrArg (b * ·) h4
      nlinarith [this, hdm]

/-! ### The trial quotient of long division (Theorems A and B) -/

/-- A number written as a leading part `a` followed by `k` digits that make a tail `r` with
`0 ≤ r < b ^ k`. In the section, `u = (u_n u_(n-1) ... u_0)_b` has the leading part
`u_n b + u_(n-1)` and a tail of `k = n - 1` digits, and `v` has the leading part `v_(n-1)` and a
tail of `k = n - 1` digits. -/
def withTail (b : ℤ) (k : ℕ) (a r : ℤ) : ℤ := a * b ^ k + r

/-- The trial quotient `q̂ = min (⌊U / v_(n-1)⌋, b - 1)`, where `U = u_n b + u_(n-1)`. -/
def qhat (b U vt : ℤ) : ℤ := min (U / vt) (b - 1)

/-- Theorem A, in abstract form: the true quotient is at most the trial quotient, and below `b`. -/
theorem quot_le_core {b B U ur vt vr : ℤ} (hB : 0 < B) (hU : 0 ≤ U) (hur0 : 0 ≤ ur)
    (hur : ur < B) (hvt : 0 < vt) (hvr0 : 0 ≤ vr)
    (hlt : U * B + ur < b * (vt * B + vr)) :
    (U * B + ur) / (vt * B + vr) ≤ U / vt ∧ (U * B + ur) / (vt * B + vr) ≤ b - 1 := by
  have hv : 0 < vt * B + vr := by positivity
  set u := U * B + ur with hu
  set v := vt * B + vr with hvdef
  have hq0 : 0 ≤ u / v := Int.ediv_nonneg (by positivity) hv.le
  have hqv : u / v * v ≤ u := Int.ediv_mul_le u hv.ne'
  have hqb : u / v < b := by
    rw [Int.ediv_lt_iff_lt_mul hv]
    linarith
  refine ⟨?_, by omega⟩
  rw [Int.le_ediv_iff_mul_le hvt]
  have h1 : u / v * vt * B ≤ u / v * v := by
    have : u / v * vt * B = u / v * (vt * B) := by ring
    rw [this, hvdef]
    nlinarith [mul_nonneg hq0 hvr0]
  have h2 : u / v * vt * B < (U + 1) * B := by nlinarith
  exact Int.lt_add_one_iff.mp (lt_of_mul_lt_mul_right h2 hB.le)

/-- The trial quotient is at most `2` above the true quotient when `v_(n-1) ≥ ⌊b / 2⌋`, abstract
form. -/
theorem qhat_le_core {b B U ur vt vr : ℤ} (hb : 2 ≤ b) (hB : 0 < B) (hU : 0 ≤ U) (hur0 : 0 ≤ ur)
    (hvt : b / 2 ≤ vt) (hvr0 : 0 ≤ vr) (hvr : vr < B) :
    qhat b U vt ≤ (U * B + ur) / (vt * B + vr) + 2 := by
  have hvt1 : 0 < vt := by omega
  have hv : 0 < vt * B + vr := by positivity
  set u := U * B + ur with hu
  set v := vt * B + vr with hvdef
  by_contra hcon
  rw [not_le] at hcon
  have hq0 : 0 ≤ u / v := Int.ediv_nonneg (by positivity) hv.le
  have hm : u / v + 3 ≤ U / vt ∧ u / v + 3 ≤ b - 1 := by
    unfold qhat at hcon
    rcases le_total (U / vt) (b - 1) with h | h
    · rw [min_eq_left h] at hcon
      omega
    · rw [min_eq_right h] at hcon
      omega
  have h1 : (u / v + 3) * vt ≤ U := (Int.le_ediv_iff_mul_le hvt1).1 hm.1
  have hdm := Int.mul_ediv_add_emod u v
  have hmod : u % v < v := Int.emod_lt_of_pos _ hv
  have hu1 : u < (u / v + 1) * v := by nlinarith
  have h2 : (u / v + 1) * v < (u / v + 1) * ((vt + 1) * B) := by
    apply mul_lt_mul_of_pos_left _ (by omega)
    rw [hvdef]
    nlinarith
  have h3 : U * B < (u / v + 1) * (vt + 1) * B := by
    have : U * B ≤ u := by
      rw [hu]
      linarith
    nlinarith
  have h4 : U < (u / v + 1) * (vt + 1) := lt_of_mul_lt_mul_right h3 hB.le
  have h5 : 2 * vt < u / v + 1 := by nlinarith
  omega

/-- Theorem A: the trial quotient is not smaller than the true quotient. The dividend has the
leading part `u_n b + u_(n-1)` and `k = n - 1` more digits, the divisor has the leading part
`v_(n-1) ≥ 1` and `k` more digits, and `u < b v`. -/
theorem quot_le_qhat (b : ℤ) (k : ℕ) (hb : 2 ≤ b) (un un1 ur vt vr : ℤ)
    (hun : 0 ≤ un) (hun1 : 0 ≤ un1) (hur0 : 0  ≤ ur) (hur : ur < b ^ k)
    (hvt : 0 < vt) (hvr0 : 0 ≤ vr)
    (hlt : withTail b k (un * b + un1) ur < b * withTail b k vt vr) :
    withTail b k (un * b + un1) ur / withTail b k vt vr ≤ qhat b (un * b + un1) vt := by
  unfold withTail at *
  have hB : 0 < b ^ k := by positivity
  have hU : 0 ≤ un * b + un1 := by positivity
  obtain ⟨h1, h2⟩ := quot_le_core hB hU hur0 hur hvt hvr0 hlt
  exact le_min h1 h2

/-- Theorem B: if `v_(n-1) ≥ ⌊b / 2⌋`, then `q̂ - 2 ≤ q ≤ q̂`, where `q` is the quotient `⌊u / v⌋`.
Stated over `ℤ`, with `n ≥ 1` and `k = n - 1`. -/
theorem trial_quotient_bounds (b : ℤ) (k : ℕ) (hb : 2 ≤ b) (un un1 ur vt vr : ℤ)
    (hun : 0 ≤ un) (hun1 : 0 ≤ un1) (hur0 : 0 ≤ ur) (hur : ur < b ^ k)
    (hvt : b / 2 ≤ vt) (hvr0 : 0 ≤ vr) (hvr : vr < b ^ k)
    (hlt : withTail b k (un * b + un1) ur < b * withTail b k vt vr) :
    qhat b (un * b + un1) vt - 2 ≤ withTail b k (un * b + un1) ur / withTail b k vt vr ∧
      withTail b k (un * b + un1) ur / withTail b k vt vr ≤ qhat b (un * b + un1) vt := by
  have hvt1 : 0 < vt := by omega
  have hB : 0 < b ^ k := by positivity
  have hU : 0 ≤ un * b + un1 := by positivity
  refine ⟨?_, quot_le_qhat b k hb un un1 ur vt vr hun hun1 hur0 hur hvt1 hvr0 hlt⟩
  have := qhat_le_core (b := b) (B := b ^ k) (U := un * b + un1) (ur := ur) (vt := vt) (vr := vr)
    hb hB hU hur0 hvt hvr0 hvr
  unfold withTail
  linarith

/-! ### Further bounds on the trial quotient (exercises 17 to 21) -/

/-- Exercise 17: if the leading digit of `u` equals the leading digit `v_(n-1) ≥ ⌊b / 2⌋` of `v`,
then the quotient is `b - 1` or `b - 2`. -/
theorem quot_top_eq (b : ℤ) (k : ℕ) (un1 ur vt vr : ℤ) (hb : 2 ≤ b) (hun1 : 0 ≤ un1)
    (hur0 : 0 ≤ ur) (hur : ur < b ^ k) (hvt : b / 2 ≤ vt)
    (hvr0 : 0 ≤ vr) (hvr : vr < b ^ k)
    (hlt : withTail b k (vt * b + un1) ur < b * withTail b k vt vr) :
    withTail b k (vt * b + un1) ur / withTail b k vt vr = b - 1 ∨
      withTail b k (vt * b + un1) ur / withTail b k vt vr = b - 2 := by
  have hb0 : 0 < b := by omega
  have hvt1 : 0 < vt := by omega
  have hB : 0 < b ^ k := by positivity
  unfold withTail at *
  generalize b ^ k = B at *
  have hv : 0 < vt * B + vr := by positivity
  have hU : 0 ≤ vt * b + un1 := by positivity
  obtain ⟨_, h2⟩ := quot_le_core hB hU hur0 hur hvt1 hvr0 hlt
  have h3 : (b - 2) * (vt * B + vr) ≤ (b - 2) * ((vt + 1) * B) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : (b - 2) * (vt + 1) ≤ vt * b := by
    have : b ≤ 2 * vt + 2 := by omega
    nlinarith
  have h5 : (b - 2) * (vt + 1) * B ≤ vt * b * B := mul_le_mul_of_nonneg_right h4 hB.le
  have h6 : vt * b * B ≤ (vt * b + un1) * B + ur := by nlinarith [mul_nonneg hun1 hB.le]
  have h7 : b - 2 ≤ ((vt * b + un1) * B + ur) / (vt * B + vr) := by
    rw [Int.le_ediv_iff_mul_le hv]
    nlinarith
  omega

/-- Exercise 18: the quotient is at least `⌊(u_n b + u_(n-1)) / (v_(n-1) + 1)⌋`. -/
theorem quot_ge_lower (b : ℤ) (k : ℕ) (un un1 ur vt vr : ℤ) (hb : 2 ≤ b) (hun : 0 ≤ un)
    (hun1 : 0 ≤ un1) (hur0 : 0 ≤ ur) (_hur : ur < b ^ k) (hvt : 0 ≤ vt)
    (_hvr0 : 0 ≤ vr) (hvr : vr < b ^ k) (hv : 0 < withTail b k vt vr) :
    (un * b + un1) / (vt + 1) ≤ withTail b k (un * b + un1) ur / withTail b k vt vr := by
  have hb0 : 0 < b := by omega
  have hB : 0 < b ^ k := by positivity
  unfold withTail at *
  generalize b ^ k = B at *
  have hU : 0 ≤ un * b + un1 := by positivity
  have hQ0 : 0 ≤ (un * b + un1) / (vt + 1) := Int.ediv_nonneg hU (by omega)
  have hQ := Int.ediv_mul_le (un * b + un1) (show vt + 1 ≠ 0 by omega)
  rw [Int.le_ediv_iff_mul_le hv]
  have h1 : (un * b + un1) / (vt + 1) * (vt * B + vr) ≤
      (un * b + un1) / (vt + 1) * ((vt + 1) * B) :=
    mul_le_mul_of_nonneg_left (by linarith) hQ0
  have h2 : (un * b + un1) / (vt + 1) * (vt + 1) * B ≤ (un * b + un1) * B :=
    mul_le_mul_of_nonneg_right hQ hB.le
  nlinarith

/-- The shared core of exercises 19 to 21: `u = W C + r` and `v = V C + s`, where `W` and `V` hold
the three leading digits of `u` and the two leading digits of `v`. -/
theorem test_core {C W V ur vr qh : ℤ} (hC : 0 < C) (hur : ur < C) (hvr0 : 0 ≤ vr) (hqh : 0 < qh)
    (hW : W + 1 ≤ qh * V) : W * C + ur < qh * (V * C + vr) := by
  have e : W * C ≤ (qh * V - 1) * C := mul_le_mul_of_nonneg_right (by linarith) hC.le
  nlinarith [mul_nonneg hqh.le hvr0]

/-- Exercise 19: if `q̂ v_(n-2) > b r̂ + u_(n-2)`, where `r̂ = u_n b + u_(n-1) - q̂ v_(n-1)`, then
`q < q̂`. Here `n - 2 = j`, so that `u` has the three leading digits `u_n, u_(n-1), u_(n-2)` and
a tail of `j` digits, and `v` has the two leading digits `v_(n-1), v_(n-2)` and a tail of `j`
digits. -/
theorem quot_lt_of_test (b : ℤ) (j : ℕ) (un un1 un2 ur vt vn2 vr qh : ℤ) (hb : 2 ≤ b)
    (hun : 0 ≤ un) (hun1 : 0 ≤ un1) (hun2 : 0 ≤ un2) (_hur0 : 0 ≤ ur) (hur : ur < b ^ j)
    (hvt : 0 < vt) (hvn2 : 0 ≤ vn2) (hvr0 : 0 ≤ vr) (_hvr : vr < b ^ j)
    (htest : b * (un * b + un1 - qh * vt) + un2 < qh * vn2) :
    withTail b j ((un * b + un1) * b + un2) ur / withTail b j (vt * b + vn2) vr < qh := by
  have hb0 : 0 < b := by omega
  have hC : 0 < b ^ j := by positivity
  have hU : 0 ≤ un * b + un1 := by positivity
  have hqh : 0 < qh := by
    by_contra hq
    rw [not_lt] at hq
    nlinarith [mul_nonneg (neg_nonneg.2 hq) hvn2, mul_nonneg (mul_nonneg (neg_nonneg.2 hq) hvt.le) hb0.le,
      mul_nonneg hb0.le hU]
  have hv : 0 < withTail b j (vt * b + vn2) vr := by
    unfold withTail
    positivity
  rw [Int.ediv_lt_iff_lt_mul hv]
  unfold withTail
  have := test_core (C := b ^ j) (W := (un * b + un1) * b + un2) (V := vt * b + vn2) (ur := ur)
    (vr := vr) (qh := qh) hC hur hvr0 hqh (by nlinarith)
  linarith

/-- The facts of exercises 20 and 21: with `q̂ = ⌊U / v_(n-1)⌋` below `b` and the test of step D3
passed, `q ≤ q̂ ≤ q + 1`, and `q̂ (v_(n-1) b + v_(n-2)) b^j ≤ u`. -/
theorem trial_core (b : ℤ) (j : ℕ) (un un1 un2 ur vt vn2 vr : ℤ) (hb : 2 ≤ b)
    (hun : 0 ≤ un) (hun1 : 0 ≤ un1) (hun2 : 0 ≤ un2) (hun2' : un2 < b) (hur0 : 0 ≤ ur)
    (hur : ur < b ^ j) (hvt : 0 < vt) (hvn2 : 0 ≤ vn2) (_hvn2' : vn2 < b) (hvr0 : 0 ≤ vr)
    (hvr : vr < b ^ j)
    (hlt : withTail b j ((un * b + un1) * b + un2) ur < b * withTail b j (vt * b + vn2) vr)
    (hqb : (un * b + un1) / vt < b)
    (htest : (un * b + un1) / vt * vn2 ≤ b * (un * b + un1 - (un * b + un1) / vt * vt) + un2) :
    withTail b j ((un * b + un1) * b + un2) ur / withTail b j (vt * b + vn2) vr ≤
        (un * b + un1) / vt ∧
      (un * b + un1) / vt ≤
        withTail b j ((un * b + un1) * b + un2) ur / withTail b j (vt * b + vn2) vr + 1 ∧
      (un * b + un1) / vt * (vt * b + vn2) * b ^ j ≤
        withTail b j ((un * b + un1) * b + un2) ur := by
  have hb0 : 0 < b := by omega
  have hC : 0 < b ^ j := by positivity
  have hU : 0 ≤ un * b + un1 := by positivity
  have hqh0 : 0 ≤ (un * b + un1) / vt := Int.ediv_nonneg hU hvt.le
  unfold withTail at *
  generalize b ^ j = C at *
  generalize hQ : (un * b + un1) / vt = qh at *
  have hV : 0 < (vt * b + vn2) * C + vr := by positivity
  have hW : qh * (vt * b + vn2) ≤ (un * b + un1) * b + un2 := by linarith
  have hA : qh * (vt * b + vn2) * C ≤ ((un * b + un1) * b + un2) * C + ur := by
    have := mul_le_mul_of_nonneg_right hW hC.le
    linarith
  -- Theorem A, with the tail `un2 * C + ur` of `b * C` positions
  have hbC : 0 < b * C := by positivity
  have hq1 := quot_le_core (b := b) (B := b * C) (U := un * b + un1) (ur := un2 * C + ur)
    (vt := vt) (vr := vn2 * C + vr) hbC hU (by positivity)
    (by nlinarith [mul_nonneg (show 0 ≤ b - un2 - 1 by omega) hC.le]) hvt (by positivity)
    (by nlinarith)
  have e1 : (un * b + un1) * (b * C) + (un2 * C + ur) = ((un * b + un1) * b + un2) * C + ur := by
    ring
  have e2 : vt * (b * C) + (vn2 * C + vr) = (vt * b + vn2) * C + vr := by ring
  rw [e1, e2, hQ] at hq1
  obtain ⟨hq2, hq3⟩ := hq1
  refine ⟨hq2, ?_, hA⟩
  by_contra hcon
  rw [not_le] at hcon
  set u := ((un * b + un1) * b + un2) * C + ur with hu
  set v := (vt * b + vn2) * C + vr with hv
  have hdm := Int.mul_ediv_add_emod u v
  have hmod : u % v < v := Int.emod_lt_of_pos _ hV
  have hmod0 : 0 ≤ u % v := Int.emod_nonneg _ hV.ne'
  have hq0 : 0 ≤ u / v := Int.ediv_nonneg (by positivity) hV.le
  have hb1 : u < (u / v + 1) * v := by linarith
  have hb2 : (u / v + 1) * v < (u / v + 1) * (((vt * b + vn2) + 1) * C) := by
    apply mul_lt_mul_of_pos_left _ (by omega)
    rw [hv]
    linarith
  have hb3 : qh * (vt * b + vn2) * C < (u / v + 1) * ((vt * b + vn2) + 1) * C := by
    have e4 : (u / v + 1) * (((vt * b + vn2) + 1) * C) =
        (u / v + 1) * ((vt * b + vn2) + 1) * C := by ring
    linarith
  have hb4 : qh * (vt * b + vn2) < (u / v + 1) * ((vt * b + vn2) + 1) :=
    lt_of_mul_lt_mul_right hb3 hC.le
  have hvb : b ≤ vt * b + vn2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ vt by omega) hb0.le]
  have hb5 : (u / v + 2) * (vt * b + vn2) ≤ qh * (vt * b + vn2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

/-- Exercise 20: with `q̂ = ⌊(u_n b + u_(n-1)) / v_(n-1)⌋ < b` and `q̂ v_(n-2) ≤ b r̂ + u_(n-2)`,
the trial quotient is `q` or `q + 1`. -/
theorem trial_eq_or_succ (b : ℤ) (j : ℕ) (un un1 un2 ur vt vn2 vr : ℤ) (hb : 2 ≤ b)
    (hun : 0 ≤ un) (hun1 : 0 ≤ un1) (hun2 : 0 ≤ un2) (hun2' : un2 < b) (hur0 : 0 ≤ ur)
    (hur : ur < b ^ j) (hvt : 0 < vt) (hvn2 : 0 ≤ vn2) (hvn2' : vn2 < b) (hvr0 : 0 ≤ vr)
    (hvr : vr < b ^ j)
    (hlt : withTail b j ((un * b + un1) * b + un2) ur < b * withTail b j (vt * b + vn2) vr)
    (hqb : (un * b + un1) / vt < b)
    (htest : (un * b + un1) / vt * vn2 ≤ b * (un * b + un1 - (un * b + un1) / vt * vt) + un2) :
    (un * b + un1) / vt =
        withTail b j ((un * b + un1) * b + un2) ur / withTail b j (vt * b + vn2) vr ∨
      withTail b j ((un * b + un1) * b + un2) ur / withTail b j (vt * b + vn2) vr =
        (un * b + un1) / vt - 1 := by
  obtain ⟨h1, h2, _⟩ := trial_core b j un un1 un2 ur vt vn2 vr hb hun hun1 hun2 hun2' hur0 hur
    hvt hvn2 hvn2' hvr0 hvr hlt hqb htest
  omega

/-- Exercise 21: if moreover `v_(n-1) ≥ ⌊b / 2⌋` and `q̂ ≠ q`, then `u mod v ≥ (1 - 2 / b) v`,
written as `(b - 2) v ≤ b (u mod v)`. -/
theorem trial_wrong_remainder (b : ℤ) (j : ℕ) (un un1 un2 ur vt vn2 vr : ℤ) (hb : 2 ≤ b)
    (hun : 0 ≤ un) (hun1 : 0 ≤ un1) (hun2 : 0 ≤ un2) (hun2' : un2 < b) (hur0 : 0 ≤ ur)
    (hur : ur < b ^ j) (hvt : b / 2 ≤ vt) (hvn2 : 0 ≤ vn2) (hvn2' : vn2 < b) (hvr0 : 0 ≤ vr)
    (hvr : vr < b ^ j)
    (hlt : withTail b j ((un * b + un1) * b + un2) ur < b * withTail b j (vt * b + vn2) vr)
    (hqb : (un * b + un1) / vt < b)
    (htest : (un * b + un1) / vt * vn2 ≤ b * (un * b + un1 - (un * b + un1) / vt * vt) + un2)
    (hne : (un * b + un1) / vt ≠
      withTail b j ((un * b + un1) * b + un2) ur / withTail b j (vt * b + vn2) vr) :
    (b - 2) * withTail b j (vt * b + vn2) vr ≤
      b * (withTail b j ((un * b + un1) * b + un2) ur % withTail b j (vt * b + vn2) vr) := by
  have hb0 : 0 < b := by omega
  have hvt1 : 0 < vt := by omega
  obtain ⟨h1, h2, h3⟩ := trial_core b j un un1 un2 ur vt vn2 vr hb hun hun1 hun2 hun2' hur0 hur
    hvt1 hvn2 hvn2' hvr0 hvr hlt hqb htest
  have hC : 0 < b ^ j := by positivity
  unfold withTail at *
  generalize b ^ j = C at *
  generalize hQ : (un * b + un1) / vt = qh at *
  have hV : 0 < (vt * b + vn2) * C + vr := by positivity
  set u := ((un * b + un1) * b + un2) * C + ur with hu
  set v := (vt * b + vn2) * C + vr with hv
  have hdm := Int.mul_ediv_add_emod u v
  have hq : qh = u / v + 1 := by omega
  have e3 : v * (u / v + 1) = ((vt * b + vn2) * C + vr) * (u / v + 1) := by rw [← hv]
  have t1 : v - u % v ≤ qh * vr := by
    rw [hq] at h3 ⊢
    nlinarith [e3]
  have hqb' : qh ≤ b - 1 := by omega
  have s1 : qh * vr ≤ (b - 1) * vr := mul_le_mul_of_nonneg_right hqb' hvr0
  have s2 : (b - 1) * vr ≤ (b - 1) * C := mul_le_mul_of_nonneg_left hvr.le (by omega)
  have s3 : (b - 1) * C ≤ 2 * vt * C := mul_le_mul_of_nonneg_right (by omega) hC.le
  have s4 : b * (v - u % v) ≤ b * (2 * vt * C) := mul_le_mul_of_nonneg_left (by linarith) hb0.le
  have s5 : b * (2 * vt * C) ≤ 2 * v := by nlinarith [mul_nonneg hvn2 hC.le]
  nlinarith

/-! ### Exercises 23 and 43: two facts on integer parts -/

/-- Exercise 23: for `1 ≤ v < b`, with `d = ⌊b / (v + 1)⌋`, the numbers satisfy
`⌊b / 2⌋ ≤ v d < (v + 1) d ≤ b`. All divisions are floors of naturals, as in the book. -/
theorem normalize_bounds (b v : ℕ) (hv : 1 ≤ v) (hvb : v < b) :
    b / 2 ≤ v * (b / (v + 1)) ∧ v * (b / (v + 1)) < (v + 1) * (b / (v + 1)) ∧
      (v + 1) * (b / (v + 1)) ≤ b := by
  have hd : 1 ≤ b / (v + 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hdm := Nat.mod_add_div b (v + 1)
  have hr : b % (v + 1) < v + 1 := Nat.mod_lt _ (by omega)
  have hle := Nat.mul_div_le b (v + 1)
  generalize b / (v + 1) = d at *
  refine ⟨?_, ?_, hle⟩
  · obtain ⟨v', rfl⟩ := Nat.exists_eq_add_of_le hv
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
    have : b ≤ 2 * ((1 + v') * (1 + d')) + 1 := by nlinarith [Nat.zero_le (v' * d')]
    omega
  · nlinarith

/-- Exercise 43: the integer `w = ⌊(t / 256 + t) / 256⌋` with `t = u v + 128` is a nearest integer
to `u v / 255` for `0 ≤ u, v ≤ 255`: no integer is closer. -/
theorem nearest_div255 (u v : ℕ) (hu : u ≤ 255) (hv : v ≤ 255) (z : ℤ) :
    |255 * ⌊(((u * v + 128 : ℕ) : ℚ) / 256 + ((u * v + 128 : ℕ) : ℚ)) / 256⌋ - (u * v : ℕ)| ≤
      |255 * z - (u * v : ℕ)| := by
  have hp : u * v ≤ 65025 := by nlinarith [Nat.mul_le_mul hu hv]
  have e : (((u * v + 128 : ℕ) : ℚ) / 256 + ((u * v + 128 : ℕ) : ℚ)) / 256 =
      ((((257 * ((u * v + 128 : ℕ) : ℤ)) : ℤ) : ℚ)) / ((65536 : ℕ) : ℚ) := by
    push_cast
    ring
  rw [e, Rat.floor_intCast_div_natCast]
  generalize u * v = p at *
  have key : ∀ d z : ℤ, 65536 * d ≤ 257 * ((p : ℤ) + 128) → 257 * ((p : ℤ) + 128) < 65536 * (d + 1) →
      |255 * d - (p : ℤ)| ≤ |255 * z - (p : ℤ)| := by
    intro d z h1 h2
    have a : 255 * d ≤ (p : ℤ) + 127 := by omega
    have b : (p : ℤ) ≤ 255 * d + 127 := by omega
    have c1 : 255 * z ≤ 255 * d - 255 ∨ z = d ∨ 255 * d + 255 ≤ 255 * z := by omega
    simp only [abs_eq_max_neg, max_def]
    rcases c1 with c1 | c1 | c1
    · split_ifs <;> linarith
    · subst c1
      split_ifs <;> linarith
    · split_ifs <;> linarith
  exact key _ z (by omega) (by omega)

end TAOCP.S4_3_1
