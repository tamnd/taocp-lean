/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.3.2: modular arithmetic

A number `u` is represented by its residues `u mod m₁, ..., u mod m_r` modulo pairwise coprime
moduli. This file proves the facts that the section rests on.

* Theorem C (the Chinese remainder theorem) for any window `a ≤ u < a + m` of integers, with
  `m = m₁ ⋯ m_r`: at most one solution (`theoremC_unique`), and a solution built from the
  constants `M_j = (m / m_j)^φ(m_j)` of (7), (8) and formula (9) (`bigM_modEq_self`,
  `bigM_modEq_other`, `theoremC_formula`, `theoremC`). The nonconstructive proof by counting
  gives `residues_bijective`: `u ↦ (u mod m₁, ..., u mod m_r)` is a bijection from `[0, m)` onto
  the product of the ranges `[0, m_j)`. Mathlib's ring isomorphism `ZMod.prodEquivPi` (the general
  form of `ZMod.chineseRemainder`, whose inverse is computed by `Nat.chineseRemainder`) sends the
  class of `u` to its residues (`prodEquivPi_intCast`), so the componentwise `+`, `-` and `×` of
  (2), (3), (4) agree with the operations modulo `m` (`residue_add`, `residue_sub`,
  `residue_mul`).
* The formulas (11) and (12) for addition and subtraction without division.
* Moduli `2^e - 1`: the operations `⊕`, `⊗`, `⊖` of (16), (17), (18) on `e`-bit numbers, proved to
  stay below `2^e` and to be congruent to the sum, product and difference (`oplus_spec`,
  `otimes_spec`, `ominus_spec`); the rule (19) `gcd(2^e - 1, 2^f - 1) = 2^gcd(e,f) - 1` and (20)
  from Mathlib, with the coprimality criterion and the five moduli for a 32-bit word checked by
  `decide +kernel`; the block sum (22) that reduces a binary number modulo `2^e - 1`.
* The greedy choice (13) of odd moduli below `100`.
* Garner's conversion (24), (25) to mixed-radix form with constants `c_ij m_i ≡ 1 (mod m_j)`:
  the digits satisfy (26) (`garner_spec`), and they give back every `u` in `[0, m)` from its
  residues (`garner_recovers`). The example of exercise 1 is checked by `decide +kernel`.
* Theorem S (Szabó) on the impossibility of a sign test that looks at fewer than `m₁` values of
  the first residue.

Left out: the discussion of word sizes and parallel hardware, the use of modular arithmetic for
linear equations, and the symmetric range (10).
-/

open Finset

open scoped Function

namespace TAOCP.S4_3_2

/-! ## Theorem C -/

section TheoremC

variable {ι : Type*} [Fintype ι]

/-- Fact (i) of the text: a number that is a multiple of each of pairwise coprime moduli is a
multiple of their product. Here in the form of congruences. -/
theorem modEq_prod_of_forall {m : ι → ℕ} (hco : Pairwise (Nat.Coprime on m)) {u v : ℤ}
    (h : ∀ j, u ≡ v [ZMOD m j]) : u ≡ v [ZMOD ∏ j, m j] := by
  rw [Int.modEq_iff_dvd]
  exact Fintype.prod_dvd_of_coprime (fun i j hij => Nat.isCoprime_iff_coprime.2 (hco hij))
    (fun j => Int.modEq_iff_dvd.1 (h j))

/-- Theorem C, uniqueness: two solutions of (6) in the same window of length `m` are equal. -/
theorem theoremC_unique {m : ι → ℕ} (hco : Pairwise (Nat.Coprime on m)) {a u v : ℤ}
    (hu : a ≤ u ∧ u < a + ∏ j, (m j : ℤ)) (hv : a ≤ v ∧ v < a + ∏ j, (m j : ℤ))
    (h : ∀ j, u ≡ v [ZMOD m j]) : u = v := by
  have hd := Int.modEq_iff_dvd.1 (modEq_prod_of_forall hco h)
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> linarith)
  linarith

/-- The product of all moduli except `m j`, that is `m / m_j`. -/
def cof (m : ι → ℕ) [DecidableEq ι] (j : ι) : ℕ := ∏ k ∈ univ.erase j, m k

theorem mul_cof (m : ι → ℕ) [DecidableEq ι] (j : ι) : m j * cof m j = ∏ k, m k :=
  mul_prod_erase univ m (mem_univ j)

/-- The constant `M_j = (m / m_j)^φ(m_j)` of (8). -/
def bigM (m : ι → ℕ) [DecidableEq ι] (j : ι) : ℕ := cof m j ^ Nat.totient (m j)

/-- The first half of (7): `M_j ≡ 1 (mod m_j)`, by Euler's theorem. -/
theorem bigM_modEq_self [DecidableEq ι] {m : ι → ℕ} (hco : Pairwise (Nat.Coprime on m)) (j : ι) :
    bigM m j ≡ 1 [MOD m j] :=
  Nat.ModEq.pow_totient (Nat.Coprime.prod_left fun _ hk => hco (ne_of_mem_erase hk))

/-- The second half of (7): `M_j ≡ 0 (mod m_k)` for `k ≠ j`. -/
theorem bigM_modEq_other [DecidableEq ι] {m : ι → ℕ} (hpos : ∀ j, 0 < m j) {j k : ι}
    (hjk : k ≠ j) : m k ∣ bigM m j :=
  (dvd_prod_of_mem m (mem_erase.2 ⟨hjk, mem_univ k⟩)).trans
    (dvd_pow_self _ (Nat.totient_pos.2 (hpos j)).ne')

/-- Formula (9): the number `a + ((u₁ M₁ + ⋯ + u_r M_r - a) mod m)`. -/
def solution [DecidableEq ι] (m : ι → ℕ) (a : ℤ) (w : ι → ℤ) : ℤ :=
  a + ((∑ j, w j * bigM m j) - a) % ∏ j, (m j : ℤ)

/-- Formula (9) satisfies the conditions (6). -/
theorem theoremC_formula [DecidableEq ι] {m : ι → ℕ} (hpos : ∀ j, 0 < m j)
    (hco : Pairwise (Nat.Coprime on m)) (a : ℤ) (w : ι → ℤ) :
    a ≤ solution m a w ∧ solution m a w < a + ∏ j, (m j : ℤ) ∧
      ∀ k, solution m a w ≡ w k [ZMOD m k] := by
  have hP : 0 < ∏ j, (m j : ℤ) := prod_pos fun j _ => by exact_mod_cast hpos j
  refine ⟨?_, ?_, fun k => ?_⟩
  · have := Int.emod_nonneg ((∑ j, w j * bigM m j) - a) hP.ne'
    unfold solution; linarith
  · have := Int.emod_lt_of_pos ((∑ j, w j * bigM m j) - a) hP
    unfold solution; linarith
  · have hdvd : (m k : ℤ) ∣ ∏ j, (m j : ℤ) := dvd_prod_of_mem _ (mem_univ k)
    have h1 : solution m a w ≡ ∑ j, w j * bigM m j [ZMOD m k] := by
      have := ((Int.mod_modEq ((∑ j, w j * bigM m j) - a) _).of_dvd hdvd).add_left a
      unfold solution
      simpa using this
    refine h1.trans ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [sum_eq_single k]
    · have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (bigM_modEq_self hco k)
      rw [this]; simp
    · intro j _ hjk
      rw [(ZMod.natCast_eq_zero_iff _ _).2 (bigM_modEq_other hpos (Ne.symm hjk)), mul_zero]
    · simp

/-- Theorem C: for pairwise coprime positive moduli and any integers `a, u₁, ..., u_r` there is
exactly one integer `u` with `a ≤ u < a + m` and `u ≡ u_j (mod m_j)` for all `j`. -/
theorem theoremC {m : ι → ℕ} (hpos : ∀ j, 0 < m j) (hco : Pairwise (Nat.Coprime on m))
    (a : ℤ) (w : ι → ℤ) :
    ∃! u : ℤ, a ≤ u ∧ u < a + ∏ j, (m j : ℤ) ∧ ∀ j, u ≡ w j [ZMOD m j] := by
  classical
  obtain ⟨h1, h2, h3⟩ := theoremC_formula hpos hco a w
  refine ⟨solution m a w, ⟨h1, h2, h3⟩, fun v hv => ?_⟩
  exact theoremC_unique hco ⟨hv.1, hv.2.1⟩ ⟨h1, h2⟩ fun j => (hv.2.2 j).trans (h3 j).symm

/-- The nonconstructive proof of Theorem C: the map `u ↦ (u mod m₁, ..., u mod m_r)` from
`[0, m)` to the tuples with `0 ≤ v_j < m_j` is one to one, and both sets have `m` elements, so it
is a bijection. -/
theorem residues_bijective [DecidableEq ι] {m : ι → ℕ} (hpos : ∀ j, 0 < m j)
    (hco : Pairwise (Nat.Coprime on m)) :
    Function.Bijective
      (fun u : Fin (∏ j, m j) => fun j => (⟨u % m j, Nat.mod_lt _ (hpos j)⟩ : Fin (m j))) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun u v huv => ?_, by simp⟩
  have h : ∀ j, (u : ℤ) ≡ (v : ℤ) [ZMOD m j] := fun j => by
    have := congrArg Fin.val (congrFun huv j)
    exact Int.natCast_modEq_iff.2 this
  have := theoremC_unique hco (a := 0) (u := u) (v := v)
    ⟨by positivity, by simpa using (by exact_mod_cast u.2 : (u : ℤ) < ((∏ j, m j : ℕ) : ℤ))⟩
    ⟨by positivity, by simpa using (by exact_mod_cast v.2 : (v : ℤ) < ((∏ j, m j : ℕ) : ℤ))⟩ h
  exact Fin.ext (by exact_mod_cast this)

/-- Mathlib's Chinese remainder isomorphism `ZMod.prodEquivPi` sends the class of an integer `u`
modulo `m` to the tuple of its classes modulo the `m_j`. As a ring isomorphism it carries the
sum, difference and product modulo `m` to the componentwise operations (2), (3), (4). -/
theorem prodEquivPi_intCast {m : ι → ℕ} (hco : Pairwise (Nat.Coprime on m)) (u : ℤ) :
    ZMod.prodEquivPi m hco (u : ZMod (∏ j, m j)) = fun j => (u : ZMod (m j)) := by
  funext j
  rw [ZMod.prodEquivPi_apply, ZMod.castHom_apply, ZMod.cast_intCast (dvd_prod_of_mem m (mem_univ j))]

/-- Rule (2): the residue of `(u + v) mod m` is the sum of the residues, reduced. -/
theorem residue_add (m : ι → ℕ) (u v : ℤ) (j : ι) :
    (u + v) % (∏ k, (m k : ℤ)) % m j = (u % m j + v % m j) % m j := by
  rw [Int.emod_emod_of_dvd _ (dvd_prod_of_mem _ (mem_univ j)), Int.add_emod]

/-- Rule (3): the residue of `(u - v) mod m` is the difference of the residues, reduced. -/
theorem residue_sub (m : ι → ℕ) (u v : ℤ) (j : ι) :
    (u - v) % (∏ k, (m k : ℤ)) % m j = (u % m j - v % m j) % m j := by
  rw [Int.emod_emod_of_dvd _ (dvd_prod_of_mem _ (mem_univ j)), Int.sub_emod]

/-- Rule (4): the residue of `u v mod m` is the product of the residues, reduced. -/
theorem residue_mul (m : ι → ℕ) (u v : ℤ) (j : ι) :
    (u * v) % (∏ k, (m k : ℤ)) % m j = (u % m j * (v % m j)) % m j := by
  rw [Int.emod_emod_of_dvd _ (dvd_prod_of_mem _ (mem_univ j)), Int.mul_emod]

end TheoremC

/-- The example of the text: for `0 ≤ u < v ≤ 1000` the residues modulo `7`, `11` and `13` cannot
all agree, since `7 · 11 · 13 = 1001`. -/
theorem residues_7_11_13 (u v : ℕ) (huv : u < v) (hv : v ≤ 1000) :
    ¬ (u % 7 = v % 7 ∧ u % 11 = v % 11 ∧ u % 13 = v % 13) := by
  rintro ⟨h7, h11, h13⟩
  have d7 : (7 : ℕ) ∣ v - u := (Nat.modEq_iff_dvd' huv.le).1 h7
  have d11 : (11 : ℕ) ∣ v - u := (Nat.modEq_iff_dvd' huv.le).1 h11
  have d13 : (13 : ℕ) ∣ v - u := (Nat.modEq_iff_dvd' huv.le).1 h13
  have : 7 * 11 * 13 ∣ v - u :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d7 d11) d13
  have := Nat.le_of_dvd (by omega) this
  omega

/-! ## Addition and subtraction without division -/

/-- Formula (11): for `0 ≤ u, v < m`, `(u + v) mod m = u + v - m [u + v ≥ m]`. -/
theorem add_mod_formula {m u v : ℤ} (hu : 0 ≤ u ∧ u < m) (hv : 0 ≤ v ∧ v < m) :
    (u + v) % m = u + v - m * (if m ≤ u + v then 1 else 0) := by
  split_ifs with h
  · rw [show u + v = (u + v - m) + m * 1 by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by linarith) (by linarith)]
    ring
  · rw [Int.emod_eq_of_lt (by linarith) (by linarith)]; ring

/-- Formula (12): for `0 ≤ u, v < m`, `(u - v) mod m = u - v + m [u < v]`. -/
theorem sub_mod_formula {m u v : ℤ} (hu : 0 ≤ u ∧ u < m) (hv : 0 ≤ v ∧ v < m) :
    (u - v) % m = u - v + m * (if u < v then 1 else 0) := by
  split_ifs with h
  · rw [show u - v = (u - v + m) + m * (-1) by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by linarith) (by linarith)]
    ring
  · rw [Int.emod_eq_of_lt (by linarith) (by linarith)]; ring

/-! ## Moduli of the form `2^e - 1` -/

/-- The addition (16) on `e`-bit numbers: `(u + v) mod 2^e + [u + v ≥ 2^e]`. -/
def oplus (e u v : ℕ) : ℕ := (u + v) % 2 ^ e + if 2 ^ e ≤ u + v then 1 else 0

/-- The multiplication (17): the lower half `u v mod 2^e` and the upper half `⌊u v / 2^e⌋` of
the product, added by `⊕`. -/
def otimes (e u v : ℕ) : ℕ := oplus e (u * v % 2 ^ e) (u * v / 2 ^ e)

/-- The subtraction (18): `(u - v) mod 2^e - [u < v]`. -/
def ominus (e : ℕ) (u v : ℤ) : ℤ := (u - v) % 2 ^ e - if u < v then 1 else 0

/-- `2^e ≡ 1 (mod 2^e - 1)`. The subtraction does not truncate, since `2^e ≥ 1`. -/
theorem two_pow_modEq_one (e : ℕ) : 2 ^ e ≡ 1 [MOD 2 ^ e - 1] :=
  ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 dvd_rfl).symm

/-- `⊕` keeps `e`-bit numbers `e`-bit and computes the sum modulo `2^e - 1` (convention (15)).
The subtraction does not truncate, since `2^e ≥ 1`. -/
theorem oplus_spec {e u v : ℕ} (hu : u < 2 ^ e) (hv : v < 2 ^ e) :
    oplus e u v < 2 ^ e ∧ oplus e u v ≡ u + v [MOD 2 ^ e - 1] := by
  unfold oplus
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  split_ifs with h
  · have hm : (u + v) % 2 ^ e = u + v - 2 ^ e := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    refine ⟨by omega, ?_⟩
    rw [Nat.modEq_iff_dvd' (by omega), show u + v - (u + v - 2 ^ e + 1) = 2 ^ e - 1 by omega]
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by simp [Nat.ModEq]⟩

/-- `⊗` keeps `e`-bit numbers `e`-bit and computes the product modulo `2^e - 1`. -/
theorem otimes_spec {e u v : ℕ} (hu : u < 2 ^ e) (hv : v < 2 ^ e) :
    otimes e u v < 2 ^ e ∧ otimes e u v ≡ u * v [MOD 2 ^ e - 1] := by
  have hp : 0 < 2 ^ e := Nat.two_pow_pos e
  have hq : u * v / 2 ^ e < 2 ^ e :=
    (Nat.div_lt_iff_lt_mul hp).2 (Nat.mul_lt_mul'' hu hv)
  obtain ⟨h1, h2⟩ := oplus_spec (Nat.mod_lt (u * v) hp) hq
  refine ⟨h1, h2.trans ?_⟩
  have key : u * v / 2 ^ e ≡ 2 ^ e * (u * v / 2 ^ e) [MOD 2 ^ e - 1] := by
    simpa using ((two_pow_modEq_one e).symm.mul_right (u * v / 2 ^ e))
  calc u * v % 2 ^ e + u * v / 2 ^ e ≡ u * v % 2 ^ e + 2 ^ e * (u * v / 2 ^ e) [MOD 2 ^ e - 1] :=
        key.add_left _
    _ = u * v := by rw [add_comm, Nat.div_add_mod]

/-- `⊖` keeps `e`-bit numbers `e`-bit and computes the difference modulo `2^e - 1`. -/
theorem ominus_spec {e : ℕ} {u v : ℤ} (hu : 0 ≤ u ∧ u < 2 ^ e) (hv : 0 ≤ v ∧ v < 2 ^ e) :
    0 ≤ ominus e u v ∧ ominus e u v < 2 ^ e ∧ ominus e u v ≡ u - v [ZMOD 2 ^ e - 1] := by
  unfold ominus
  split_ifs with h
  · rw [show u - v = (u - v + 2 ^ e) + 2 ^ e * (-1) by ring, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by linarith) (by linarith)]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨-1, by ring⟩
  · rw [Int.emod_eq_of_lt (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith, by simp [Int.ModEq]⟩

/-- Rule (19), from Mathlib: `gcd(2^e - 1, 2^f - 1) = 2^gcd(e,f) - 1`. The subtractions do not
truncate, since every power of `2` is at least `1`. -/
theorem gcd_two_pow_sub_one (e f : ℕ) :
    Nat.gcd (2 ^ e - 1) (2 ^ f - 1) = 2 ^ Nat.gcd e f - 1 :=
  Nat.pow_sub_one_gcd_pow_sub_one 2 e f

/-- Identity (20), from Mathlib: `(2^e - 1) mod (2^f - 1) = 2^(e mod f) - 1`. The subtractions do
not truncate, since every power of `2` is at least `1`. -/
theorem two_pow_sub_one_mod (e f : ℕ) :
    (2 ^ e - 1) % (2 ^ f - 1) = 2 ^ (e % f) - 1 :=
  Nat.pow_sub_one_mod_pow_sub_one 2 f e

/-- By (19), `2^e - 1` and `2^f - 1` are relatively prime if and only if `e` and `f` are. The
subtractions do not truncate, since every power of `2` is at least `1`. -/
theorem coprime_two_pow_sub_one_iff (e f : ℕ) :
    Nat.Coprime (2 ^ e - 1) (2 ^ f - 1) ↔ Nat.Coprime e f := by
  rw [Nat.Coprime, Nat.Coprime, gcd_two_pow_sub_one]
  have h1 : 1 ≤ 2 ^ Nat.gcd e f := Nat.one_le_two_pow
  constructor
  · intro h
    have : 2 ^ Nat.gcd e f = 2 ^ 1 := by omega
    exact Nat.pow_right_injective le_rfl this
  · intro h
    rw [h]
    norm_num

/-- The five moduli for a word of 32 bits: `2^32 - 1`, `2^31 - 1`, `2^29 - 1`, `2^27 - 1`,
`2^25 - 1` are pairwise coprime, and their product exceeds `2^143`. -/
theorem word32_moduli :
    [2 ^ 32 - 1, 2 ^ 31 - 1, 2 ^ 29 - 1, 2 ^ 27 - 1, 2 ^ 25 - 1].Pairwise Nat.Coprime ∧
      2 ^ 143 < (2 ^ 32 - 1) * (2 ^ 31 - 1) * (2 ^ 29 - 1) * (2 ^ 27 - 1) * (2 ^ 25 - 1) := by
  decide +kernel

/-- The block sum (22): `u` is congruent modulo `2^e - 1` to the sum of its digits in radix
`2^e`, its `e`-bit blocks. The subtraction does not truncate, since `2^e ≥ 1`. -/
theorem modEq_block_sum {e : ℕ} (he : 0 < e) (u : ℕ) :
    u ≡ (Nat.digits (2 ^ e) u).sum [MOD 2 ^ e - 1] := by
  rcases Nat.lt_or_ge e 2 with h | h
  · obtain rfl : e = 1 := by omega
    exact Nat.modEq_one
  · apply Nat.modEq_digits_sum
    have h4 : 4 ≤ 2 ^ e := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h
    rw [Nat.mod_eq_sub_mod (by omega), show 2 ^ e - (2 ^ e - 1) = 1 by omega,
      Nat.mod_eq_of_lt (by omega)]

/-! ## The greedy choice of moduli -/

/-- The greedy choice of moduli below `B` in the text: scan the odd numbers `n > 1` below `B`
downward and keep `n` when it is relatively prime to every modulus kept so far. -/
def greedy (B : ℕ) : List ℕ :=
  ((List.range B).reverse.filter (fun n => n % 2 == 1 && 1 < n)).foldl
    (fun acc n => if acc.all (fun k => Nat.gcd k n == 1) then acc ++ [n] else acc) []

/-- The first six moduli (13) of the greedy choice for a word size of `100`. -/
theorem greedy_100_take :
    (greedy 100).take 6 = [99, 97, 95, 91, 89, 83] := by
  decide +kernel

/-! ## Garner's conversion to mixed-radix form -/

section Garner

/-- The product `m₀ m₁ ⋯ m_{k-1}` of the first `k` moduli (indices start at `0`). -/
def radixProd (m : ℕ → ℕ) (k : ℕ) : ℤ := ∏ i ∈ range k, (m i : ℤ)

/-- The value (25) of the mixed-radix digits `v₀, ..., v_{n-1}`:
`v₀ + v₁ m₀ + v₂ m₀ m₁ + ⋯ + v_{n-1} m₀ ⋯ m_{n-2}`. -/
def mixedRadix (m : ℕ → ℕ) (v : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ range n, v k * radixProd m k

/-- The inner loop of (24) for the digit `j`: start with `u_j mod m_j`, and at step `i` replace
`x` by `(x - v_i) c_ij mod m_j`. -/
def garnerLoop (m : ℕ → ℕ) (c : ℕ → ℕ → ℤ) (u v : ℕ → ℤ) (j : ℕ) : ℕ → ℤ
  | 0 => u j % m j
  | i + 1 => (garnerLoop m c u v j i - v i) * c i j % m j

/-- The first `n` digits computed by (24), in order. -/
def garnerList (m : ℕ → ℕ) (c : ℕ → ℕ → ℤ) (u : ℕ → ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => garnerList m c u n ++
      [garnerLoop m c u (fun i => (garnerList m c u n).getD i 0) n n]

/-- The digit `v_j` of (24): the loop for `j` run for `j` steps on the digits before it. -/
def garner (m : ℕ → ℕ) (c : ℕ → ℕ → ℤ) (u : ℕ → ℤ) (j : ℕ) : ℤ :=
  (garnerList m c u (j + 1)).getD j 0

variable {m : ℕ → ℕ} {c : ℕ → ℕ → ℤ} {u : ℕ → ℤ}

theorem length_garnerList (n : ℕ) : (garnerList m c u n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [garnerList, ih]

theorem garnerList_getD {i n : ℕ} (h : i < n) :
    (garnerList m c u n).getD i 0 = garner m c u i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge i n with h' | h'
    · rw [garnerList, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [length_garnerList]; exact h'),
        ← List.getD_eq_getElem?_getD, ih h']
    · obtain rfl : i = n := by omega
      rfl

theorem garnerLoop_congr {v v' : ℕ → ℤ} (j : ℕ) {k : ℕ} (h : ∀ i < k, v i = v' i) :
    garnerLoop m c u v j k = garnerLoop m c u v' j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [garnerLoop]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

/-- The digit `v_j` is the loop for `j` run on the digits `v₀, ..., v_{j-1}`. -/
theorem garner_eq (j : ℕ) : garner m c u j = garnerLoop m c u (garner m c u) j j := by
  unfold garner
  rw [garnerList, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [length_garnerList]), length_garnerList, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  exact garnerLoop_congr j fun i hi => garnerList_getD hi

theorem radixProd_succ (k : ℕ) : radixProd m (k + 1) = radixProd m k * m k := by
  simp [radixProd, prod_range_succ]

theorem mixedRadix_succ (v : ℕ → ℤ) (k : ℕ) :
    mixedRadix m v (k + 1) = mixedRadix m v k + v k * radixProd m k := by
  simp [mixedRadix, sum_range_succ]

/-- The invariant of the loop (exercise 8): after `i ≤ j` steps,
`m₀ ⋯ m_{i-1} x ≡ u_j - (v₀ + v₁ m₀ + ⋯ + v_{i-1} m₀ ⋯ m_{i-2}) (mod m_j)`. -/
theorem garnerLoop_invariant (v : ℕ → ℤ) {j : ℕ}
    (hc : ∀ i < j, c i j * m i ≡ 1 [ZMOD m j]) :
    ∀ i ≤ j, ((radixProd m i * garnerLoop m c u v j i : ℤ) : ZMod (m j)) =
      ((u j - mixedRadix m v i : ℤ) : ZMod (m j)) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [radixProd, mixedRadix, garnerLoop, ZMod.intCast_mod]
  | succ i ih =>
    intro hi
    have IH := ih (by omega)
    have hcj : ((c i j : ℤ) : ZMod (m j)) * (m i : ZMod (m j)) = 1 := by
      have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (hc i (by omega))
      push_cast at this
      exact this
    rw [radixProd_succ, mixedRadix_succ, garnerLoop]
    push_cast [ZMod.intCast_mod] at IH ⊢
    linear_combination (↑(radixProd m i) * (↑(garnerLoop m c u v j i) - ↑(v i))) * hcj + IH

/-- A loop value lies in `[0, m_j)`. -/
theorem garnerLoop_range (v : ℕ → ℤ) {j : ℕ} (hm : 0 < m j) (i : ℕ) :
    0 ≤ garnerLoop m c u v j i ∧ garnerLoop m c u v j i < m j := by
  have hm' : (0 : ℤ) < m j := by exact_mod_cast hm
  cases i with
  | zero => exact ⟨Int.emod_nonneg _ hm'.ne', Int.emod_lt_of_pos _ hm'⟩
  | succ i => exact ⟨Int.emod_nonneg _ hm'.ne', Int.emod_lt_of_pos _ hm'⟩

/-- The digits of (24) satisfy `0 ≤ v_j < m_j`. -/
theorem garner_range {j : ℕ} (hm : 0 < m j) : 0 ≤ garner m c u j ∧ garner m c u j < m j := by
  rw [garner_eq]; exact garnerLoop_range _ hm _

/-- Mixed-radix digits with `0 ≤ v_k < m_k` give a value in `[0, m₀ ⋯ m_{n-1})`. -/
theorem mixedRadix_range (v : ℕ → ℤ) (n : ℕ) (hv : ∀ k < n, 0 ≤ v k ∧ v k < m k) :
    0 ≤ mixedRadix m v n ∧ mixedRadix m v n < radixProd m n := by
  induction n with
  | zero => simp [mixedRadix, radixProd]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun k hk => hv k (by omega)
    obtain ⟨h3, h4⟩ := hv n (by omega)
    have hP : 0 ≤ radixProd m n := by linarith
    rw [mixedRadix_succ, radixProd_succ]
    constructor
    · nlinarith
    · nlinarith

/-- Exercise 8, the congruences (26): the value (25) of the digits (24) is congruent to `u_j`
modulo `m_j`, for every `j < r`. -/
theorem garner_modEq {r j : ℕ} (hj : j < r) (hc : ∀ i < j, c i j * m i ≡ 1 [ZMOD m j]) :
    mixedRadix m (garner m c u) r ≡ u j [ZMOD m j] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  induction r, hj using Nat.le_induction with
  | base =>
    have := garnerLoop_invariant (u := u) (garner m c u) hc j le_rfl
    rw [← garner_eq] at this
    rw [mixedRadix_succ]
    push_cast at this ⊢
    linear_combination this
  | succ r hr ih =>
    rw [mixedRadix_succ]
    have h0 : ((radixProd m r : ℤ) : ZMod (m j)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_prod_of_mem _ (mem_range.2 (by omega))
    push_cast at ih ⊢
    rw [h0, mul_zero, add_zero, ih]

/-- Garner's method, (24) to (26): if `c_ij m_i ≡ 1 (mod m_j)` for `i < j < r`, the value
`u = v_{r-1} m_{r-2} ⋯ m₀ + ⋯ + v₁ m₀ + v₀` of the digits (24) satisfies `0 ≤ u < m₀ ⋯ m_{r-1}`
and `u ≡ u_j (mod m_j)` for every `j < r`. -/
theorem garner_spec {r : ℕ} (hm : ∀ j < r, 0 < m j)
    (hc : ∀ i j, i < j → j < r → c i j * m i ≡ 1 [ZMOD m j]) :
    0 ≤ mixedRadix m (garner m c u) r ∧ mixedRadix m (garner m c u) r < radixProd m r ∧
      ∀ j < r, mixedRadix m (garner m c u) r ≡ u j [ZMOD m j] := by
  obtain ⟨h1, h2⟩ := mixedRadix_range (garner m c u) r fun k hk => garner_range (hm k hk)
  exact ⟨h1, h2, fun j hj => garner_modEq hj fun i hi => hc i j hi hj⟩

/-- Constants as in (23) make the moduli pairwise coprime. -/
theorem isCoprime_of_inverse {i j : ℕ} (h : c i j * m i ≡ 1 [ZMOD m j]) :
    IsCoprime (m i : ℤ) (m j : ℤ) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h.symm
  exact ⟨c i j, -k, by linear_combination hk⟩

/-- Garner's method recovers the number: if `0 ≤ x < m₀ ⋯ m_{r-1}` and `u_j ≡ x (mod m_j)` for
each `j < r`, then the value (25) of the digits (24) is `x`. -/
theorem garner_recovers {r : ℕ} (hm : ∀ j < r, 0 < m j)
    (hc : ∀ i j, i < j → j < r → c i j * m i ≡ 1 [ZMOD m j]) {x : ℤ}
    (hx : 0 ≤ x ∧ x < radixProd m r) (hu : ∀ j < r, u j ≡ x [ZMOD m j]) :
    mixedRadix m (garner m c u) r = x := by
  obtain ⟨h1, h2, h3⟩ := garner_spec (u := u) hm hc
  have hd : radixProd m r ∣ x - mixedRadix m (garner m c u) r := by
    unfold radixProd
    refine prod_dvd_of_coprime (fun i hi j hj hij => ?_) fun j hj => ?_
    · rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact isCoprime_of_inverse (hc i j h (mem_range.1 hj))
      · exact (isCoprime_of_inverse (hc j i h (mem_range.1 hi))).symm
    · exact Int.modEq_iff_dvd.1 ((h3 j (mem_range.1 hj)).trans (hu j (mem_range.1 hj)))
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> linarith)
  linarith

/-- The moduli `7, 11, 13` of exercise 1. -/
def m71113 (i : ℕ) : ℕ := [7, 11, 13].getD i 1

/-- The constants (23) for `7, 11, 13`: `c₀₁ = 8`, `c₀₂ = 2`, `c₁₂ = 6`. -/
def c71113 (i j : ℕ) : ℤ :=
  if i = 0 ∧ j = 1 then 8 else if i = 0 ∧ j = 2 then 2 else if i = 1 ∧ j = 2 then 6 else 0

/-- The residues `1, 6, 5` of exercise 1. -/
def u71113 (i : ℕ) : ℤ := [1, 6, 5].getD i 0

theorem c71113_spec : ∀ i j, i < j → j < 3 → c71113 i j * m71113 i ≡ 1 [ZMOD m71113 j] := by
  have h : ∀ j < 3, ∀ i < j, (c71113 i j * m71113 i) % m71113 j = 1 % m71113 j := by
    decide +kernel
  exact fun i j hij hj => h j hj i hij

/-- Garner's method on exercise 1: the digits are `1, 7, 6` and the number is
`6 · 7 · 11 + 7 · 7 + 1 = 512`. -/
theorem garner_example :
    garnerList m71113 c71113 u71113 3 = [1, 7, 6] ∧
      mixedRadix m71113 (garner m71113 c71113 u71113) 3 = 512 := by
  decide +kernel

/-- Exercise 7: the digit `v_j` of (24) is `(u_j - (v₀ + m₀ (v₁ + ⋯ + m_{j-2} v_{j-1}))) C_j mod m_j`
with the single constant `C_j = c_{0j} c_{1j} ⋯ c_{(j-1)j}`. The nested sum is the value (25) of
the first `j` digits. -/
theorem garner_eq_prod {j : ℕ} (hm : 0 < m j) (hc : ∀ i < j, c i j * m i ≡ 1 [ZMOD m j]) :
    garner m c u j =
      ((u j - mixedRadix m (garner m c u) j) * ∏ i ∈ range j, c i j) % m j := by
  have inv := garnerLoop_invariant (u := u) (garner m c u) hc j le_rfl
  rw [← garner_eq] at inv
  have hprod : ((∏ i ∈ range j, c i j : ℤ) : ZMod (m j)) * ((radixProd m j : ℤ) : ZMod (m j)) =
      1 := by
    unfold radixProd
    push_cast
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i hi => ?_
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (hc i (mem_range.1 hi))
    push_cast at this
    exact this
  have h2 : ((garner m c u j : ℤ) : ZMod (m j)) =
      (((u j - mixedRadix m (garner m c u) j) * ∏ i ∈ range j, c i j : ℤ) : ZMod (m j)) := by
    push_cast at inv hprod ⊢
    linear_combination (-(garner m c u j : ZMod (m j))) * hprod +
      (∏ i ∈ range j, (c i j : ZMod (m j))) * inv
  rw [ZMod.intCast_eq_intCast_iff'] at h2
  rw [← h2]
  exact (Int.emod_eq_of_lt (garner_range hm).1 (garner_range hm).2).symm

/-- Exercise 9: the residue `u_j` from the mixed-radix digits by Horner's rule modulo `m_j`,
`u_j = (v₀ + m₀ (v₁ + m₁ (⋯ + m_{j-1} v_j))) mod m_j`, each step reduced modulo `m_j`. -/
def toResidue (m : ℕ → ℕ) (v : ℕ → ℤ) (j : ℕ) : ℤ :=
  (List.range j).foldr (fun i s => (v i + m i * s) % m j) (v j % m j)

theorem foldr_horner (v : ℕ → ℤ) (q n : ℕ) (x : ℤ) :
    (((List.range n).foldr (fun i s => (v i + m i * s) % (q : ℤ)) x : ℤ) : ZMod q) =
      ((mixedRadix m v n + radixProd m n * x : ℤ) : ZMod q) := by
  induction n generalizing x with
  | zero => simp [mixedRadix, radixProd]
  | succ n ih =>
    rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, ih,
      mixedRadix_succ, radixProd_succ]
    push_cast [ZMod.intCast_mod]
    ring

theorem toResidue_range (v : ℕ → ℤ) {j : ℕ} (hm : 0 < m j) :
    0 ≤ toResidue m v j ∧ toResidue m v j < m j := by
  have hm' : (0 : ℤ) < m j := by exact_mod_cast hm
  unfold toResidue
  cases j with
  | zero => exact ⟨Int.emod_nonneg _ hm'.ne', Int.emod_lt_of_pos _ hm'⟩
  | succ j =>
    rw [List.range_succ_eq_map, List.foldr_cons]
    exact ⟨Int.emod_nonneg _ hm'.ne', Int.emod_lt_of_pos _ hm'⟩

/-- Horner's rule of exercise 9 gives the residue modulo `m_j` of the value (25) of any `r > j`
digits. -/
theorem toResidue_eq (v : ℕ → ℤ) {r j : ℕ} (hj : j < r) (hm : 0 < m j) :
    toResidue m v j = mixedRadix m v r % m j := by
  have hrest : ∀ n, j + 1 ≤ n → ((mixedRadix m v n : ℤ) : ZMod (m j)) =
      ((mixedRadix m v (j + 1) : ℤ) : ZMod (m j)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have h0 : ((radixProd m n : ℤ) : ZMod (m j)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_prod_of_mem _ (mem_range.2 (by omega))
      rw [mixedRadix_succ]
      push_cast
      rw [h0, mul_zero, add_zero, ih]
  have h2 : ((toResidue m v j : ℤ) : ZMod (m j)) = ((mixedRadix m v r : ℤ) : ZMod (m j)) := by
    unfold toResidue
    rw [foldr_horner, hrest r hj, mixedRadix_succ]
    push_cast [ZMod.intCast_mod]
    ring
  rw [ZMod.intCast_eq_intCast_iff'] at h2
  rw [← h2]
  exact (Int.emod_eq_of_lt (toResidue_range v hm).1 (toResidue_range v hm).2).symm

end Garner

/-! ## Theorem S -/

/-- Theorem S (Szabó). Let the moduli `m₀, m₁, ..., m_r` be positive and pairwise coprime with
product `m`, let `m₀² < m`, and let `m₀ ≤ L ≤ m - m₀`. If `g` takes fewer than `m₀` values on
`0, 1, ..., m₀ - 1`, there are `u` and `v` that `g` and the other residues cannot tell apart, with
`0 ≤ u < L ≤ v < m`. So no test of the range of a number that looks at fewer than `m₀` values of
its first residue can work. The bound `L ≤ m - m₀` is written `L + m₀ ≤ m`. -/
theorem theoremS {r : ℕ} (m : Fin (r + 1) → ℕ) (hpos : ∀ j, 0 < m j)
    (hco : Pairwise (Nat.Coprime on m)) (hm : m 0 ^ 2 < ∏ j, m j) {L : ℕ} (hL1 : m 0 ≤ L)
    (hL2 : L + m 0 ≤ ∏ j, m j) {α : Type*} [DecidableEq α] (g : ℕ → α)
    (hg : ((range (m 0)).image g).card < m 0) :
    ∃ u v : ℕ, g (u % m 0) = g (v % m 0) ∧ (∀ j : Fin r, u % m j.succ = v % m j.succ) ∧
      u < L ∧ L ≤ v ∧ v < ∏ j, m j := by
  -- two residues with the same value of `g`
  obtain ⟨a, ha, b, hb, hab, hgab⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (s := range (m 0)) (by simpa using hg)
      (f := g) (fun x hx => mem_image_of_mem g hx)
  rw [mem_range] at ha hb
  set M' := ∏ j : Fin r, m j.succ with hM'
  have hprod : ∏ j, m j = m 0 * M' := Fin.prod_univ_succ m
  have hcop : Nat.Coprime (m 0) M' :=
    Nat.Coprime.prod_right fun j _ => hco (Fin.succ_ne_zero j).symm
  have hM'pos : 0 < M' := prod_pos fun j _ => hpos j.succ
  have h0 := hpos 0
  -- `m₀ < M'`
  have hlt : m 0 < M' := by
    rw [hprod, sq] at hm
    exact Nat.lt_of_mul_lt_mul_left hm
  -- `v ≡ b (mod m₀)` and `v ≡ a (mod M')`
  obtain ⟨v, hv1, hv2⟩ := Nat.chineseRemainder hcop b a
  set v' := v % (m 0 * M')
  have hv'1 : v' ≡ b [MOD m 0] := ((Nat.mod_modEq v _).of_mul_right _).trans hv1
  have hv'2 : v' ≡ a [MOD M'] := ((Nat.mod_modEq v _).of_mul_left _).trans hv2
  have hv'lt : v' < m 0 * M' := Nat.mod_lt _ (Nat.mul_pos h0 hM'pos)
  have ha' : a % M' = a := Nat.mod_eq_of_lt (by omega)
  have hb' : b % m 0 = b := Nat.mod_eq_of_lt hb
  have ha0 : a % m 0 = a := Nat.mod_eq_of_lt ha
  -- `v' ≥ a + M'`
  have hv'ge : a + M' ≤ v' := by
    have h1 : v' % M' = a := by rw [← ha']; exact hv'2
    have h2 : v' ≠ a := by
      intro h
      have : v' % m 0 = b := by rw [← hb']; exact hv'1
      rw [h, ha0] at this
      exact hab this
    have := Nat.div_add_mod v' M'
    have h3 : v' / M' ≠ 0 := by
      intro h0'
      rw [h0', mul_zero, zero_add, h1] at this
      exact h2 this.symm
    have : M' ≤ M' * (v' / M') := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h3)
    omega
  have hdvd : ∀ j : Fin r, m j.succ ∣ M' := fun j => dvd_prod_of_mem _ (mem_univ j)
  have hv'b : v' % m 0 = b := by rw [← hb']; exact hv'1
  rw [hprod] at hL2 ⊢
  by_cases hL : L ≤ v'
  · refine ⟨a, v', ?_, fun j => (hv'2.of_dvd (hdvd j)).symm, by omega, hL, hv'lt⟩
    rw [ha0, hv'b]
    exact hgab
  · -- the pair `(v' - m₀, a + m - m₀)`
    have hm0M : m 0 ≤ m 0 * M' := Nat.le_mul_of_pos_right _ hM'pos
    have hvm : m 0 ≤ v' := by omega
    refine ⟨v' - m 0, a + m 0 * M' - m 0, ?_, fun j => ?_, by omega, by omega, by omega⟩
    · have e1 : (v' - m 0) % m 0 = b := by rw [← hv'b, ← Nat.mod_eq_sub_mod hvm]
      have e2 : (a + m 0 * M' - m 0) % m 0 = a := by
        rw [show a + m 0 * M' - m 0 = a + m 0 * (M' - 1) by
          rw [Nat.mul_sub_one]; omega, Nat.add_mul_mod_self_left, ha0]
      rw [e1, e2]
      exact hgab.symm
    · change v' - m 0 ≡ a + m 0 * M' - m 0 [MOD m j.succ]
      rw [Nat.modEq_iff_dvd, Nat.cast_sub hvm, Nat.cast_sub (by omega : m 0 ≤ a + m 0 * M')]
      have h1 := Nat.modEq_iff_dvd.1 (hv'2.of_dvd (hdvd j))
      obtain ⟨k, hk⟩ := hdvd j
      have : ((a + m 0 * M' : ℕ) : ℤ) - m 0 - ((v' : ℤ) - m 0) =
          ((a : ℤ) - v') + m j.succ * (m 0 * k) := by
        rw [hk]; push_cast; ring
      rw [this]
      exact dvd_add h1 (dvd_mul_right _ _)

end TAOCP.S4_3_2
