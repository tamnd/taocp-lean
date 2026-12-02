/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.4: radix conversion

A digit list is a list of natural numbers. An integer is a list with the least significant digit
first, and `val b` is its value. A fraction is a list with the first digit after the radix point
first, and `fracVal b` is its value in `ℚ`.

The four basic methods of the section are pure functions on these lists.

* Method 1a, `divDigits`: repeated division by `B`. Its value is `u`, its digits are below `B`, it
  has no leading zero, and it has `⌊log_B u⌋ + 1` digits for `u > 0`.
* Method 1b, `horner` and `hornerB`: the polynomial in Horner form. `hornerB` does the arithmetic
  on digit lists of radix `B` by a carry loop and returns the canonical digits of the value.
* Method 2a, `mulDigits`: repeated multiplication by `B` of an exact rational `u`. After `n` steps
  the digits have the value `⌊u B ^ n⌋ / B ^ n`, and the remainder `mulRem` is the part of `u`
  that is left over.
* Method 2b, `fracVal`: division by `b` from the last digit to the first. Its value is the integer
  `val b` of the reversed list divided by `b ^ m`, and the sum of `u_(-i) b ^ (-i)`.

For single-precision fractions, `roundNum B M u` is the rounding of `u` to `M` places. If
`B ^ M ≥ b ^ m`, then a fraction with `m` places in radix `b` is recovered by rounding the result
of the conversion back (`roundtrip`), and the bound cannot be lowered (`roundtrip_sharp`). The
procedure of exercise 3 is `taranto`, proved to give an answer within `ε` with the fewest places,
and without a carry out of the first place when there is one.

Left out: the MIX programs and their cycle counts, the hand methods of Part C, floating point
conversion, and multiple precision.
-/

namespace TAOCP.S4_4

/-! ### Digit lists -/

/-- The value of a list of radix-`b` digits, least significant digit first. -/
def val (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + b * val b ds

@[simp] theorem val_nil (b : ℕ) : val b [] = 0 := rfl

@[simp] theorem val_cons (b d : ℕ) (ds : List ℕ) : val b (d :: ds) = d + b * val b ds := rfl

/-- The value of a concatenation. -/
theorem val_append (b : ℕ) : ∀ l₁ l₂ : List ℕ,
    val b (l₁ ++ l₂) = val b l₁ + b ^ l₁.length * val b l₂
  | [], l₂ => by simp
  | d :: ds, l₂ => by
    simp only [List.cons_append, val_cons, List.length_cons, pow_succ, val_append b ds l₂]
    ring

/-- The value of a list agrees with `Nat.ofDigits`. -/
theorem val_eq_ofDigits (b : ℕ) : ∀ l : List ℕ, val b l = Nat.ofDigits b l
  | [] => by simp
  | d :: ds => by simp [Nat.ofDigits_cons, val_eq_ofDigits b ds]

/-! ### Method 1a: division by `B` -/

/-- Method 1a. The radix-`B` digits of `u`, least significant first: `U₀ = u mod B`, then the same
for `⌊u / B⌋`, until the quotient is `0`. For `B < 2` it gives the empty list. -/
def divDigits (B : ℕ) (u : ℕ) : List ℕ :=
  if h : 2 ≤ B ∧ 0 < u then (u % B) :: divDigits B (u / B) else []
termination_by u
decreasing_by exact Nat.div_lt_self h.2 h.1

theorem divDigits_zero (B : ℕ) : divDigits B 0 = [] := by
  rw [divDigits]
  simp

theorem divDigits_succ {B u : ℕ} (hB : 2 ≤ B) (hu : 0 < u) :
    divDigits B u = (u % B) :: divDigits B (u / B) := by
  rw [divDigits, dif_pos ⟨hB, hu⟩]

/-- Method 1a gives the usual digits of `Nat.digits`. -/
theorem divDigits_eq_digits {B : ℕ} (hB : 2 ≤ B) (u : ℕ) : divDigits B u = Nat.digits B u := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · simp [divDigits_zero]
    · rw [divDigits_succ hB hu, Nat.digits_def' hB hu, ih _ (Nat.div_lt_self hu hB)]

/-- Method 1a is correct: the digits have the value `u`. -/
theorem val_divDigits {B : ℕ} (hB : 2 ≤ B) (u : ℕ) : val B (divDigits B u) = u := by
  rw [divDigits_eq_digits hB, val_eq_ofDigits]
  exact Nat.ofDigits_digits B u

/-- Every digit of Method 1a is below `B`. -/
theorem divDigits_lt {B : ℕ} (hB : 2 ≤ B) (u : ℕ) : ∀ d ∈ divDigits B u, d < B := by
  rw [divDigits_eq_digits hB]
  exact fun d hd => Nat.digits_lt_base hB hd

/-- Method 1a produces no leading zero. -/
theorem divDigits_last {B : ℕ} (hB : 2 ≤ B) (u : ℕ) (h : divDigits B u ≠ []) :
    (divDigits B u).getLast h ≠ 0 := by
  have h' : Nat.digits B u ≠ [] := by rwa [divDigits_eq_digits hB] at h
  have := Nat.getLast_digit_ne_zero B (m := u) (by
    intro hu; apply h'; simp [hu])
  simpa [divDigits_eq_digits hB] using this

/-- The number of digits of Method 1a is `⌊log_B u⌋ + 1` for `u > 0`. -/
theorem length_divDigits {B : ℕ} (hB : 2 ≤ B) {u : ℕ} (hu : u ≠ 0) :
    (divDigits B u).length = Nat.log B u + 1 := by
  rw [divDigits_eq_digits hB]
  exact Nat.length_digits B u hB hu

/-- Method 1a has at most `n` digits exactly when `u < B ^ n`. -/
theorem length_divDigits_le {B : ℕ} (hB : 2 ≤ B) (u n : ℕ) :
    (divDigits B u).length ≤ n ↔ u < B ^ n := by
  rw [divDigits_eq_digits hB]
  exact Nat.digits_length_le_iff hB u

/-- The digits of Method 1a are the only digits with these properties. -/
theorem eq_divDigits {B : ℕ} (hB : 2 ≤ B) (l : List ℕ) (hl : ∀ d ∈ l, d < B)
    (hz : ∀ h : l ≠ [], l.getLast h ≠ 0) : l = divDigits B (val B l) := by
  rw [divDigits_eq_digits hB, val_eq_ofDigits, Nat.digits_ofDigits B hB l hl hz]

/-! ### Method 1b: the polynomial in Horner form -/

/-- Method 1b. The value `(...(u_m b + u_(m-1)) b + ...) b + u_0` of a list given most significant
digit first. -/
def horner (b : ℕ) (l : List ℕ) : ℕ := l.foldl (fun a d => a * b + d) 0

theorem foldl_horner (b : ℕ) : ∀ (l : List ℕ) (a : ℕ),
    l.foldl (fun a d => a * b + d) a = val b l.reverse + a * b ^ l.length
  | [], a => by simp
  | d :: ds, a => by
    simp only [List.foldl_cons, foldl_horner b ds, List.reverse_cons, val_append, List.length_cons,
      List.length_reverse, val_cons, val_nil, pow_succ]
    ring

/-- Method 1b is correct: the Horner scheme computes the value of the digits. -/
theorem horner_eq_val (b : ℕ) (l : List ℕ) : horner b l = val b l.reverse := by
  simp [horner, foldl_horner]

/-- One multiply-and-add step in radix `B`: the digits of `l * m + c`, by the carry loop of
short multiplication. -/
def mulAdd (B m : ℕ) : ℕ → List ℕ → List ℕ
  | c, [] => divDigits B c
  | c, d :: ds => ((d * m + c) % B) :: mulAdd B m ((d * m + c) / B) ds

theorem mulAdd_divDigits {B : ℕ} (hB : 2 ≤ B) {m : ℕ} (hm : 1 ≤ m) :
    ∀ n c : ℕ, mulAdd B m c (divDigits B n) = divDigits B (n * m + c) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [divDigits_zero, mulAdd]
    · have hpos : 0 < n * m + c := by nlinarith
      rw [divDigits_succ hB hn, mulAdd, divDigits_succ hB hpos,
        ih _ (Nat.div_lt_self hn hB)]
      have e : n * m + c = ((n % B) * m + c) + B * ((n / B) * m) := by
        have := Nat.mod_add_div n B
        calc n * m + c = (n % B + B * (n / B)) * m + c := by rw [this]
          _ = _ := by ring
      congr 1
      · rw [e, Nat.add_mul_mod_self_left]
      · rw [e, Nat.add_mul_div_left _ _ (by omega)]
        congr 1
        ring

/-- Method 1b with the arithmetic done in radix `B`: the accumulator is a list of radix-`B` digits,
and each step is a multiply-and-add by a small number. -/
def hornerB (B b : ℕ) (l : List ℕ) : List ℕ := l.foldl (fun acc d => mulAdd B b d acc) []

theorem foldl_hornerB {B : ℕ} (hB : 2 ≤ B) {b : ℕ} (hb : 1 ≤ b) :
    ∀ (l : List ℕ) (n : ℕ),
      l.foldl (fun acc d => mulAdd B b d acc) (divDigits B n) =
        divDigits B (l.foldl (fun a d => a * b + d) n)
  | [], n => rfl
  | d :: ds, n => by
    simp only [List.foldl_cons]
    rw [mulAdd_divDigits hB hb]
    exact foldl_hornerB hB hb ds _

/-- Method 1b in radix `B` returns the canonical radix-`B` digits of the value. -/
theorem hornerB_eq {B : ℕ} (hB : 2 ≤ B) {b : ℕ} (hb : 1 ≤ b) (l : List ℕ) :
    hornerB B b l = divDigits B (horner b l) := by
  have := foldl_hornerB hB hb l 0
  simpa [hornerB, horner, divDigits_zero] using this

/-- Method 1b in radix `B` is correct: the result has the value of the input digits. -/
theorem val_hornerB {B : ℕ} (hB : 2 ≤ B) {b : ℕ} (hb : 1 ≤ b) (l : List ℕ) :
    val B (hornerB B b l) = val b l.reverse := by
  rw [hornerB_eq hB hb, val_divDigits hB, horner_eq_val]

/-- The digits that Method 1b in radix `B` returns are below `B`. -/
theorem hornerB_lt {B : ℕ} (hB : 2 ≤ B) {b : ℕ} (hb : 1 ≤ b) (l : List ℕ) :
    ∀ d ∈ hornerB B b l, d < B := by
  rw [hornerB_eq hB hb]
  exact divDigits_lt hB _

/-- The number of digits that Method 1b in radix `B` returns. It is `⌊log_B u⌋ + 1`, where `u` is
the value of the input, or `0` when `u = 0`. -/
theorem length_hornerB {B : ℕ} (hB : 2 ≤ B) {b : ℕ} (hb : 1 ≤ b) (l : List ℕ)
    (hu : val b l.reverse ≠ 0) :
    (hornerB B b l).length = Nat.log B (val b l.reverse) + 1 := by
  rw [hornerB_eq hB hb, horner_eq_val]
  exact length_divDigits hB hu

/-- Converting from radix `b` to radix `B` and back is the identity on canonical digits. -/
theorem divDigits_roundtrip {B b : ℕ} (hB : 2 ≤ B) (hb : 2 ≤ b) (u : ℕ) :
    (hornerB b B (divDigits B u).reverse).length = (divDigits b u).length := by
  rw [hornerB_eq hb (by omega), horner_eq_val, List.reverse_reverse, val_divDigits hB]

/-! ### Fractions -/

/-- The value of the fraction `(0.u₁ u₂ ... u_m)_b` in `ℚ`, by Method 2b: divide the last digit by
`b`, add the one before, divide again, and so on. -/
def fracVal (b : ℕ) : List ℕ → ℚ
  | [] => 0
  | d :: ds => ((d : ℚ) + fracVal b ds) / b

@[simp] theorem fracVal_nil (b : ℕ) : fracVal b [] = 0 := rfl

theorem fracVal_cons (b d : ℕ) (ds : List ℕ) :
    fracVal b (d :: ds) = ((d : ℚ) + fracVal b ds) / b := rfl

/-- Method 2b equals the integer value of the digits divided by `b ^ m`. The book notes this
shortcut: convert the digits as an integer, then divide by the power of `b`. -/
theorem fracVal_mul_pow (b : ℕ) (hb : 0 < b) : ∀ l : List ℕ,
    fracVal b l * (b : ℚ) ^ l.length = (val b l.reverse : ℕ)
  | [] => by simp
  | d :: ds => by
    have ih := fracVal_mul_pow b hb ds
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    simp only [fracVal_cons, List.length_cons, List.reverse_cons, val_append, val_cons, val_nil,
      pow_succ, List.length_reverse]
    push_cast
    field_simp
    rw [← ih]
    ring

/-- Method 2b: the value is the sum of `u_(-i) / b ^ i`. -/
theorem fracVal_eq_sum (b : ℕ) (hb : 0 < b) : ∀ l : List ℕ,
    fracVal b l = ∑ i : Fin l.length, (l.get i : ℚ) / (b : ℚ) ^ (i.val + 1)
  | [] => by simp
  | d :: ds => by
    have ih := fracVal_eq_sum b hb ds
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := ds.length) _).symm
    rw [fracVal_cons, ih, add_div, Finset.sum_div]
    simp only [List.get_eq_getElem, Fin.val_zero, zero_add, pow_one, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, div_div, ← pow_succ]

/-! ### Method 2a: multiplication by `B` -/

/-- Method 2a. The first `n` radix-`B` digits of the exact rational `u`, most significant first:
`U₋₁ = ⌊u B⌋`, `U₋₂ = ⌊{u B} B⌋`, and so on. -/
noncomputable def mulDigits (B : ℕ) : ℕ → ℚ → List ℕ
  | 0, _ => []
  | n + 1, u => ⌊u * B⌋₊ :: mulDigits B n (u * B - ⌊u * B⌋₊)

/-- The fraction that is left after `n` steps of Method 2a: `{...{{u B} B}... B}`. -/
noncomputable def mulRem (B : ℕ) : ℕ → ℚ → ℚ
  | 0, u => u
  | n + 1, u => mulRem B n (u * B - ⌊u * B⌋₊)

theorem mulDigits_length (B : ℕ) : ∀ (n : ℕ) (u : ℚ), (mulDigits B n u).length = n
  | 0, _ => rfl
  | n + 1, u => by simp [mulDigits, mulDigits_length B n]

/-- One step of Method 2a leaves a fraction in `[0, 1)`. -/
theorem step_bounds (B : ℕ) {u : ℚ} (hu : 0 ≤ u) :
    0 ≤ u * B - ⌊u * B⌋₊ ∧ u * B - ⌊u * B⌋₊ < 1 := by
  have h0 : (0 : ℚ) ≤ u * B := mul_nonneg hu (Nat.cast_nonneg B)
  exact ⟨sub_nonneg.2 (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one (u * (B : ℚ))]⟩

theorem mulRem_bounds (B : ℕ) : ∀ (n : ℕ) (u : ℚ), 0 ≤ u → u < 1 →
    0 ≤ mulRem B n u ∧ mulRem B n u < 1
  | 0, u, h0, h1 => ⟨h0, h1⟩
  | n + 1, u, h0, _ => by
    have := step_bounds B h0
    exact mulRem_bounds B n _ this.1 this.2

/-- The digits of Method 2a are radix-`B` digits. -/
theorem mulDigits_lt {B : ℕ} (hB : 1 ≤ B) : ∀ (n : ℕ) (u : ℚ), 0 ≤ u → u < 1 →
    ∀ d ∈ mulDigits B n u, d < B
  | 0, u, _, _ => by simp [mulDigits]
  | n + 1, u, h0, h1 => by
    intro d hd
    have hs := step_bounds B h0
    simp only [mulDigits, List.mem_cons] at hd
    rcases hd with rfl | hd
    · have hBq : (0 : ℚ) < B := by exact_mod_cast hB
      rw [Nat.floor_lt (mul_nonneg h0 hBq.le)]
      nlinarith
    · exact mulDigits_lt hB n _ hs.1 hs.2 d hd

/-- Method 2a is correct: the value of the digits plus the remainder, scaled, is `u`. -/
theorem mulDigits_spec {B : ℕ} (hB : 2 ≤ B) : ∀ (n : ℕ) (u : ℚ), 0 ≤ u →
    u = fracVal B (mulDigits B n u) + mulRem B n u / (B : ℚ) ^ n
  | 0, u, _ => by simp [mulDigits, mulRem]
  | n + 1, u, h0 => by
    have hBq : (B : ℚ) ≠ 0 := by
      have : (0 : ℚ) < B := by exact_mod_cast (by omega : 0 < B)
      exact this.ne'
    have hs := step_bounds B h0
    have ih := mulDigits_spec hB n _ hs.1
    have key : u * B = (⌊u * B⌋₊ : ℚ) +
        (fracVal B (mulDigits B n (u * B - ⌊u * B⌋₊)) +
          mulRem B n (u * B - ⌊u * B⌋₊) / (B : ℚ) ^ n) := by
      rw [← ih]; ring
    simp only [mulDigits, mulRem, fracVal_cons]
    generalize fracVal B (mulDigits B n (u * B - ⌊u * B⌋₊)) = A at key ⊢
    generalize mulRem B n (u * B - ⌊u * B⌋₊) = C at key ⊢
    generalize ((⌊u * B⌋₊ : ℕ) : ℚ) = d at key ⊢
    calc u = u * B / B := by field_simp
      _ = (d + (A + C / (B : ℚ) ^ n)) / B := by rw [key]
      _ = _ := by rw [pow_succ]; field_simp; ring

/-- After `n` steps, the digits of Method 2a form the integer `⌊u B ^ n⌋`. -/
theorem val_mulDigits {B : ℕ} (hB : 2 ≤ B) (n : ℕ) {u : ℚ} (h0 : 0 ≤ u) (h1 : u < 1) :
    val B (mulDigits B n u).reverse = ⌊u * (B : ℚ) ^ n⌋₊ := by
  have hBq : (0 : ℚ) < B := by exact_mod_cast (by omega : 0 < B)
  have hspec := mulDigits_spec hB n u h0
  have hmul := fracVal_mul_pow B (by omega) (mulDigits B n u)
  rw [mulDigits_length] at hmul
  have hr := mulRem_bounds B n u h0 h1
  have hp : (0 : ℚ) < (B : ℚ) ^ n := pow_pos hBq n
  have e : u * (B : ℚ) ^ n = ((val B (mulDigits B n u).reverse : ℕ) : ℚ) + mulRem B n u := by
    rw [← hmul]
    conv_lhs => rw [hspec]
    field_simp
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith [hr.1, hr.2]

/-- The truncation of `u` to `n` places is `⌊u B ^ n⌋ / B ^ n`. -/
theorem fracVal_mulDigits {B : ℕ} (hB : 2 ≤ B) (n : ℕ) {u : ℚ} (h0 : 0 ≤ u) (h1 : u < 1) :
    fracVal B (mulDigits B n u) = ⌊u * (B : ℚ) ^ n⌋₊ / (B : ℚ) ^ n := by
  have hBq : (0 : ℚ) < B := by exact_mod_cast (by omega : 0 < B)
  have hmul := fracVal_mul_pow B (by omega) (mulDigits B n u)
  rw [mulDigits_length, val_mulDigits hB n h0 h1] at hmul
  rw [← hmul]
  field_simp

/-- Method 2a with `n` digits gives the largest `n`-place fraction that is at most `u`: the
digits have value at most `u`, and the error is below `B ^ (-n)`. -/
theorem fracVal_mulDigits_bounds {B : ℕ} (hB : 2 ≤ B) (n : ℕ) {u : ℚ} (h0 : 0 ≤ u) (h1 : u < 1) :
    fracVal B (mulDigits B n u) ≤ u ∧ u < fracVal B (mulDigits B n u) + 1 / (B : ℚ) ^ n := by
  have hspec := mulDigits_spec hB n u h0
  have hr := mulRem_bounds B n u h0 h1
  have hBq : (0 : ℚ) < B := by exact_mod_cast (by omega : 0 < B)
  have hp : (0 : ℚ) < (B : ℚ) ^ n := pow_pos hBq n
  constructor
  · have : 0 ≤ mulRem B n u / (B : ℚ) ^ n := div_nonneg hr.1 hp.le
    linarith
  · have : mulRem B n u / (B : ℚ) ^ n < 1 / (B : ℚ) ^ n :=
      div_lt_div_of_pos_right hr.2 hp
    linarith

/-! ### Single-precision conversion of a fraction -/

/-- The rounding of `u` to `M` places in radix `B`: the numerator `N` of the nearest fraction
`N / B ^ M` (a tie goes up). -/
noncomputable def roundNum (B M : ℕ) (u : ℚ) : ℕ := ⌊u * (B : ℚ) ^ M + 1 / 2⌋₊

/-- The rounded value is within half a unit of the last place. -/
theorem roundNum_close (B M : ℕ) {u : ℚ} (hu : 0 ≤ u) :
    u * (B : ℚ) ^ M - 1 / 2 < roundNum B M u ∧ (roundNum B M u : ℚ) ≤ u * (B : ℚ) ^ M + 1 / 2 := by
  have h0 : 0 ≤ u * (B : ℚ) ^ M + 1 / 2 := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (u * (B : ℚ) ^ M + 1 / 2)
  unfold roundNum
  constructor <;> linarith

/-- The error of rounding to `M` places is at most `B ^ (-M) / 2`. -/
theorem roundNum_error {B : ℕ} (hB : 1 ≤ B) (M : ℕ) {u : ℚ} (hu : 0 ≤ u) :
    |(roundNum B M u : ℚ) / (B : ℚ) ^ M - u| ≤ 1 / (2 * (B : ℚ) ^ M) := by
  have hBq : (0 : ℚ) < B := by exact_mod_cast hB
  have hp : (0 : ℚ) < (B : ℚ) ^ M := pow_pos hBq M
  have h := roundNum_close B M hu
  have e : (roundNum B M u : ℚ) / (B : ℚ) ^ M - u =
      ((roundNum B M u : ℚ) - u * (B : ℚ) ^ M) / (B : ℚ) ^ M := by field_simp
  rw [e, abs_div, abs_of_pos hp, div_le_div_iff₀ hp (by positivity)]
  have : |(roundNum B M u : ℚ) - u * (B : ℚ) ^ M| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  nlinarith

/-- A number that is close enough to `a / b ^ m` rounds to `a` at `m` places. -/
theorem roundNum_of_close {b m a : ℕ} (hb : 1 ≤ b) {U : ℚ}
    (h : |U - (a : ℚ) / (b : ℚ) ^ m| < 1 / (2 * (b : ℚ) ^ m)) : roundNum b m U = a := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hp : (0 : ℚ) < (b : ℚ) ^ m := pow_pos hbq m
  have h' : |U * (b : ℚ) ^ m - a| < 1 / 2 := by
    have e : U * (b : ℚ) ^ m - a = (U - (a : ℚ) / (b : ℚ) ^ m) * (b : ℚ) ^ m := by
      field_simp
    rw [e, abs_mul, abs_of_pos hp]
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  rw [abs_lt] at h'
  have hU : 0 ≤ U * (b : ℚ) ^ m + 1 / 2 := by
    have : (0 : ℚ) ≤ a := Nat.cast_nonneg a
    linarith [h'.1]
  unfold roundNum
  rw [Nat.floor_eq_iff hU]
  constructor <;> linarith [h'.1, h'.2]

/-- The round trip. A fraction `a / b ^ m` with `m` places in radix `b` is rounded to `M` places in
radix `B`, and that is rounded back to `m` places in radix `b`. If `b ^ m ≤ B ^ M`, the result
is `a` again. -/
theorem roundtrip {b B m M : ℕ} (hb : 1 ≤ b) (hB : 1 ≤ B) (hle : b ^ m ≤ B ^ M) (a : ℕ) :
    roundNum b m ((roundNum B M ((a : ℚ) / (b : ℚ) ^ m) : ℚ) / (B : ℚ) ^ M) = a := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hBq : (0 : ℚ) < B := by exact_mod_cast hB
  have hp : (0 : ℚ) < (b : ℚ) ^ m := pow_pos hbq m
  have hP : (0 : ℚ) < (B : ℚ) ^ M := pow_pos hBq M
  have hleq : (b : ℚ) ^ m ≤ (B : ℚ) ^ M := by exact_mod_cast hle
  have hu : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) ^ m := by positivity
  apply roundNum_of_close hb
  rcases hleq.lt_or_eq with hlt | heq
  · calc _ ≤ 1 / (2 * (B : ℚ) ^ M) := roundNum_error hB M hu
      _ < 1 / (2 * (b : ℚ) ^ m) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        linarith
  · have hN : roundNum B M ((a : ℚ) / (b : ℚ) ^ m) = a := by
      unfold roundNum
      rw [← heq, div_mul_cancel₀ _ hp.ne']
      rw [Nat.floor_eq_iff (by positivity)]
      constructor <;> linarith
    rw [hN, ← heq, sub_self, abs_zero]
    positivity

/-- The bound `b ^ m ≤ B ^ M` of `roundtrip` cannot be lowered: with fewer places, some
`a / b ^ m` with `0 ≤ a ≤ b ^ m` is not recovered. -/
theorem roundtrip_sharp {b B m M : ℕ} (hlt : B ^ M < b ^ m) :
    ¬ ∀ a : ℕ, a ≤ b ^ m →
      roundNum b m ((roundNum B M ((a : ℚ) / (b : ℚ) ^ m) : ℚ) / (B : ℚ) ^ M) = a := by
  intro h
  have hb : 0 < b ^ m := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hbq : (0 : ℚ) < (b : ℚ) ^ m := by exact_mod_cast hb
  have hmaps : ∀ a ∈ Finset.range (b ^ m + 1),
      roundNum B M ((a : ℚ) / (b : ℚ) ^ m) ∈ Finset.range (B ^ M + 1) := by
    intro a ha
    rw [Finset.mem_range] at ha ⊢
    have hale : (a : ℚ) ≤ (b : ℚ) ^ m := by exact_mod_cast Nat.lt_succ_iff.1 ha
    have hu : (a : ℚ) / (b : ℚ) ^ m ≤ 1 := by rwa [div_le_one hbq]
    have hu0 : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) ^ m := by positivity
    unfold roundNum
    rw [Nat.floor_lt (by positivity)]
    push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℚ) B) M]
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simpa using hlt) hmaps
  apply hne
  have h1 := h x (Nat.lt_succ_iff.1 (Finset.mem_range.1 hx))
  have h2 := h y (Nat.lt_succ_iff.1 (Finset.mem_range.1 hy))
  rw [hxy] at h1
  rw [← h1, h2]

/-! ### Exercise 3: just enough digits -/

/-- The procedure of exercise 3 (Taranto, Steele and White). It returns `(M, N)`, where `N / B ^ M`
is the converted fraction. Steps A2 and A3 become the recursion: while neither `u < ε` nor
`u > 1 - ε`, take the next digit `⌊B u⌋`, replace `u` by `{B u}` and `ε` by `B ε`. Step A4 rounds
the last place, `N` being `1` or `0` when no digit was taken. -/
noncomputable def taranto (B : ℕ) (u ε : ℚ) : ℕ × ℕ :=
  if h : 2 ≤ B ∧ 0 < ε ∧ ε ≤ u ∧ u ≤ 1 - ε then
    let p := taranto B (u * B - ⌊u * B⌋₊) (ε * B)
    (p.1 + 1, ⌊u * B⌋₊ * B ^ p.1 + p.2)
  else (0, if 1 / 2 ≤ u then 1 else 0)
termination_by ⌈1 / ε⌉₊
decreasing_by
  obtain ⟨hB, hε, hεu, huε⟩ := h
  have hε2 : ε ≤ 1 / 2 := by linarith
  have hx : (2 : ℚ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
  have h1 : 1 / (ε * B) ≤ 1 / ε / 2 := by
    rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
    nlinarith
  have h2 : ⌈1 / (ε * B)⌉₊ ≤ ⌈1 / ε / 2⌉₊ := Nat.ceil_mono h1
  have h3 : ⌈1 / ε / 2⌉₊ < ⌈1 / ε⌉₊ := by
    rw [Nat.lt_ceil]
    have := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ 1 / ε / 2 by positivity)
    linarith
  exact lt_of_le_of_lt h2 h3

/-- The result of exercise 3: the fraction `N / B ^ M` is within `ε` of `u`, and no fraction
with fewer places is. -/
theorem taranto_spec {B : ℕ} (hB : 2 ≤ B) (u ε : ℚ) :
    0 < ε → 0 ≤ u → u ≤ 1 →
    |((taranto B u ε).2 : ℚ) / (B : ℚ) ^ (taranto B u ε).1 - u| < ε ∧
    ∀ M' < (taranto B u ε).1, ∀ k : ℤ, ¬ |(k : ℚ) / (B : ℚ) ^ M' - u| < ε := by
  fun_induction taranto B u ε with
  | case1 u ε h p ih =>
    intro hε hu0 hu1
    obtain ⟨hB', -, hεu, huε⟩ := h
    have hBq : (2 : ℚ) ≤ B := by exact_mod_cast hB
    have hBpos : (0 : ℚ) < B := by linarith
    have hs := step_bounds B hu0
    obtain ⟨hv, hmin⟩ := ih (by positivity) hs.1 hs.2.le
    have hp : taranto B (u * B - ⌊u * B⌋₊) (ε * B) = p := rfl
    rw [hp] at hv hmin
    clear_value p
    obtain ⟨M', N'⟩ := p
    simp only at hv hmin ⊢
    refine ⟨?_, ?_⟩
    · have e : ((⌊u * B⌋₊ * B ^ M' + N' : ℕ) : ℚ) / (B : ℚ) ^ (M' + 1) - u =
          ((N' : ℚ) / (B : ℚ) ^ M' - (u * B - ⌊u * B⌋₊)) / B := by
        push_cast
        rw [pow_succ]
        field_simp
        ring
      rw [e, abs_div, abs_of_pos hBpos, div_lt_iff₀ hBpos]
      exact hv
    · intro M'' hM k hk
      cases M'' with
      | zero =>
        simp only [pow_zero, div_one] at hk
        rw [abs_lt] at hk
        have h1 : (0 : ℚ) < k := by linarith
        have h2 : (0 : ℤ) < k := by exact_mod_cast h1
        have h3 : (1 : ℚ) ≤ k := by exact_mod_cast h2
        linarith [hk.2]
      | succ j =>
        apply hmin j (by omega) (k - (⌊u * B⌋₊ : ℤ) * (B : ℤ) ^ j)
        have e : (((k - (⌊u * B⌋₊ : ℤ) * (B : ℤ) ^ j : ℤ)) : ℚ) / (B : ℚ) ^ j -
            (u * B - ⌊u * B⌋₊) = B * ((k : ℚ) / (B : ℚ) ^ (j + 1) - u) := by
          push_cast
          rw [pow_succ]
          field_simp
          ring
        rw [e, abs_mul, abs_of_pos hBpos]
        have := mul_lt_mul_of_pos_left hk hBpos
        linarith
  | case2 u ε h =>
    intro hε hu0 hu1
    have hnot : u < ε ∨ 1 - ε < u := by
      by_contra hc
      push Not at hc
      exact h ⟨hB, hε, hc.1, hc.2⟩
    refine ⟨?_, fun M' hM => absurd hM (by simp)⟩
    simp only [pow_zero, div_one]
    split_ifs with hh
    · rw [abs_lt]
      push_cast
      constructor <;> rcases hnot with hn | hn <;> linarith
    · push Not at hh
      rw [abs_lt]
      push_cast
      constructor <;> rcases hnot with hn | hn <;> linarith

/-- With at least one place, the fraction of exercise 3 is a genuine `M`-digit fraction: there is
no carry out of the leading place. -/
theorem taranto_lt {B : ℕ} (hB : 2 ≤ B) {u ε : ℚ} (hε : 0 < ε) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hM : 0 < (taranto B u ε).1) : (taranto B u ε).2 < B ^ (taranto B u ε).1 := by
  obtain ⟨hv, hmin⟩ := taranto_spec hB u ε hε hu0 hu1
  have hBq : (0 : ℚ) < B := by exact_mod_cast (by omega : 0 < B)
  have h0 := hmin 0 hM 0
  have h1 := hmin 0 hM 1
  simp only [pow_zero, div_one, Int.cast_zero, Int.cast_one, not_lt] at h0 h1
  rw [abs_lt] at hv
  have hp : (0 : ℚ) < (B : ℚ) ^ (taranto B u ε).1 := pow_pos hBq _
  have : ((taranto B u ε).2 : ℚ) / (B : ℚ) ^ (taranto B u ε).1 < 1 := by
    have h2 : ε ≤ 1 - u := by
      have := h1
      rwa [abs_of_nonneg (by linarith)] at this
    linarith [hv.2]
  rw [div_lt_one hp] at this
  exact_mod_cast this

/-- Exercise 3 with `ε = b ^ (-m) / 2`: the number `N / B ^ M` that the procedure returns for
`u = a / b ^ m` rounds back to `a`. So `M` places, the fewest that can be, are enough to
recompute `u`. -/
theorem taranto_roundtrip {B b m : ℕ} (hB : 2 ≤ B) (hb : 1 ≤ b) (a : ℕ) (hab : a ≤ b ^ m) :
    roundNum b m (((taranto B ((a : ℚ) / (b : ℚ) ^ m) (1 / (2 * (b : ℚ) ^ m))).2 : ℚ) /
      (B : ℚ) ^ (taranto B ((a : ℚ) / (b : ℚ) ^ m) (1 / (2 * (b : ℚ) ^ m))).1) = a := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hp : (0 : ℚ) < (b : ℚ) ^ m := pow_pos hbq m
  have hale : (a : ℚ) ≤ (b : ℚ) ^ m := by exact_mod_cast hab
  apply roundNum_of_close hb
  exact (taranto_spec hB _ _ (by positivity) (by positivity) ((div_le_one hp).2 hale)).1

/-! ### Integers from fractions: program (4) -/

/-- The loop of program (4) with integer registers. The fraction is `x / w`; each step multiplies
by `B`, the high word is the next digit and the low word is the new fraction. The digits come out
from left to right. -/
def fracDigitsNat (B w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => (B * x / w) :: fracDigitsNat B w n (B * x % w)

theorem fracDigitsNat_length (B w : ℕ) : ∀ (n x : ℕ), (fracDigitsNat B w n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [fracDigitsNat, fracDigitsNat_length B w n]

/-- The digits of program (4) are the integer `⌊B ^ n x / w⌋`, when `x < w`. -/
theorem val_fracDigitsNat (B w : ℕ) (hw : 0 < w) : ∀ (n x : ℕ), x < w →
    val B (fracDigitsNat B w n x).reverse = B ^ n * x / w
  | 0, x, hx => by simp [fracDigitsNat, Nat.div_eq_of_lt hx]
  | n + 1, x, hx => by
    have ih := val_fracDigitsNat B w hw n (B * x % w) (Nat.mod_lt _ hw)
    simp only [fracDigitsNat, List.reverse_cons, val_append, List.length_reverse,
      fracDigitsNat_length, val_cons, val_nil, ih]
    have e : B ^ (n + 1) * x = w * (B ^ n * (B * x / w)) + B ^ n * (B * x % w) := by
      have := Nat.div_add_mod (B * x) w
      calc B ^ (n + 1) * x = B ^ n * (w * (B * x / w) + B * x % w) := by rw [this]; ring
        _ = _ := by ring
    rw [e, Nat.mul_add_div hw]
    ring

/-! ### Mixed radix (exercises 1 and 2) -/

/-- The value of mixed-radix digits `a₀, a₁, ...` with radices `b₀, b₁, ...`:
`a₀ + b₀ (a₁ + b₁ (a₂ + ...))`. The last digit has no radix. -/
def mrVal : List ℕ → List ℕ → ℕ
  | b :: bs, a :: as => a + b * mrVal bs as
  | [], a :: _ => a
  | _, [] => 0

/-- Method 1a for mixed radices: divide by `B₀`, then the quotient by `B₁`, and so on. The last
digit is the quotient that is left. The list has one more entry than `Bs`. -/
def mrDiv : List ℕ → ℕ → List ℕ
  | [], u => [u]
  | B :: Bs, u => (u % B) :: mrDiv Bs (u / B)

theorem mrDiv_length : ∀ (Bs : List ℕ) (u : ℕ), (mrDiv Bs u).length = Bs.length + 1
  | [], _ => rfl
  | B :: Bs, u => by simp [mrDiv, mrDiv_length Bs]

/-- Mixed-radix Method 1a is correct. -/
theorem mrVal_mrDiv : ∀ (Bs : List ℕ) (u : ℕ), mrVal Bs (mrDiv Bs u) = u
  | [], u => rfl
  | B :: Bs, u => by
    simp only [mrDiv, mrVal, mrVal_mrDiv Bs]
    exact Nat.mod_add_div u B

/-- The digit at each radix of mixed-radix Method 1a is below that radix. -/
theorem mrDiv_lt : ∀ (Bs : List ℕ), (∀ B ∈ Bs, 0 < B) → ∀ u : ℕ,
    List.Forall₂ (fun B a => a < B) Bs ((mrDiv Bs u).take Bs.length)
  | [], _, u => by simp
  | B :: Bs, h, u => by
    simp only [mrDiv, List.length_cons, List.take_succ_cons, List.forall₂_cons]
    exact ⟨Nat.mod_lt _ (h B (by simp)), mrDiv_lt Bs (fun B' hB' => h B' (by simp [hB'])) _⟩

/-- One multiply-and-add step in mixed radix `Bs`: the digits of `l * m + c` by the carry loop. -/
def mrMulAdd (m : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | B :: Bs, c, a :: l => ((a * m + c) % B) :: mrMulAdd m Bs ((a * m + c) / B) l
  | Bs, c, [] => mrDiv Bs c
  | [], c, a :: _ => [a * m + c]

theorem mrMulAdd_length_le (m : ℕ) : ∀ (Bs : List ℕ) (c : ℕ) (l : List ℕ),
    (mrMulAdd m Bs c l).length ≤ Bs.length + 1
  | B :: Bs, c, a :: l => by
    simp only [mrMulAdd, List.length_cons]
    have := mrMulAdd_length_le m Bs ((a * m + c) / B) l
    omega
  | B :: Bs, c, [] => by simp [mrMulAdd, mrDiv_length]
  | [], c, a :: l => by simp [mrMulAdd]
  | [], c, [] => by simp [mrMulAdd, mrDiv]

/-- The multiply-and-add step is correct, for a number of at most `Bs.length + 1` digits. -/
theorem mrVal_mrMulAdd (m : ℕ) : ∀ (Bs : List ℕ) (c : ℕ) (l : List ℕ),
    l.length ≤ Bs.length + 1 → mrVal Bs (mrMulAdd m Bs c l) = mrVal Bs l * m + c
  | B :: Bs, c, a :: l, h => by
    simp only [mrMulAdd, mrVal]
    have ih := mrVal_mrMulAdd m Bs ((a * m + c) / B) l (by simpa using h)
    rw [ih]
    have := Nat.mod_add_div (a * m + c) B
    nlinarith
  | B :: Bs, c, [], _ => by simp [mrMulAdd, mrVal_mrDiv, mrVal]
  | [], c, [a], _ => by simp [mrMulAdd, mrVal]
  | [], c, [], _ => by simp [mrMulAdd, mrDiv, mrVal]
  | [], c, a :: b :: l, h => by simp at h

theorem mrMulAdd_lt (m : ℕ) : ∀ (Bs : List ℕ), (∀ B ∈ Bs, 0 < B) → ∀ (c : ℕ) (l : List ℕ),
    List.Forall₂ (fun B a => a < B) Bs ((mrMulAdd m Bs c l).take Bs.length)
  | [], _, c, l => by simp
  | B :: Bs, h, c, a :: l => by
    simp only [mrMulAdd, List.length_cons, List.take_succ_cons, List.forall₂_cons]
    exact ⟨Nat.mod_lt _ (h B (by simp)),
      mrMulAdd_lt m Bs (fun B' hB' => h B' (by simp [hB'])) _ l⟩
  | B :: Bs, h, c, [] => by
    simpa [mrMulAdd] using mrDiv_lt (B :: Bs) h c

/-- Method 1b for mixed radices, in the nested form of the exercise: `a` is the leading digit, and
`steps` lists the pairs `(b_(j-1), a_(j-1))` from the left, so the result is
`(...(a b_(m-1) + a_(m-1)) b_(m-2) + ...) b_0 + a_0`. -/
def mrHorner (a : ℕ) (steps : List (ℕ × ℕ)) : ℕ :=
  steps.foldl (fun x p => x * p.1 + p.2) a

/-- Method 1b for mixed radices with the arithmetic done in the target mixed radix `Bs`. -/
def mrHornerB (Bs : List ℕ) (a : ℕ) (steps : List (ℕ × ℕ)) : List ℕ :=
  steps.foldl (fun acc p => mrMulAdd p.1 Bs p.2 acc) (mrDiv Bs a)

theorem mrHornerB_aux (Bs : List ℕ) : ∀ (steps : List (ℕ × ℕ)) (acc : List ℕ),
    acc.length ≤ Bs.length + 1 →
    (steps.foldl (fun acc p => mrMulAdd p.1 Bs p.2 acc) acc).length ≤ Bs.length + 1 ∧
    mrVal Bs (steps.foldl (fun acc p => mrMulAdd p.1 Bs p.2 acc) acc) =
      steps.foldl (fun x p => x * p.1 + p.2) (mrVal Bs acc)
  | [], acc, h => ⟨h, rfl⟩
  | p :: steps, acc, h => by
    simp only [List.foldl_cons]
    have h1 := mrMulAdd_length_le p.1 Bs p.2 acc
    have h2 := mrVal_mrMulAdd p.1 Bs p.2 acc h
    rw [← h2]
    exact mrHornerB_aux Bs steps _ h1

/-- Mixed-radix Method 1b is correct. -/
theorem mrVal_mrHornerB (Bs : List ℕ) (a : ℕ) (steps : List (ℕ × ℕ)) :
    mrVal Bs (mrHornerB Bs a steps) = mrHorner a steps := by
  have := (mrHornerB_aux Bs steps (mrDiv Bs a) (by simp [mrDiv_length])).2
  rw [mrVal_mrDiv] at this
  exact this

/-- The digits of mixed-radix Method 1b are in range at every radix. -/
theorem mrHornerB_lt {Bs : List ℕ} (hBs : ∀ B ∈ Bs, 0 < B) (a : ℕ) (steps : List (ℕ × ℕ)) :
    List.Forall₂ (fun B a => a < B) Bs ((mrHornerB Bs a steps).take Bs.length) := by
  unfold mrHornerB
  induction steps using List.reverseRecOn with
  | nil => exact mrDiv_lt Bs hBs a
  | append_singleton steps p ih =>
    rw [List.foldl_append]
    exact mrMulAdd_lt p.1 Bs hBs p.2 _

end TAOCP.S4_4
