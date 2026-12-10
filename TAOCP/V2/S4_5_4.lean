/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 4.5.4: factoring into primes

This file formalizes the exact parts of Section 4.5.4.

* Algorithm A (trial division) as the function `trial`, run with any increasing
  sequence of trial divisors that contains every prime. The theorem `trial_eq`
  shows that it returns `Nat.primeFactorsList N`, the prime factors of `N` in
  nondecreasing order, so their product is `N` (`trial_prod`) and each one is
  prime (`trial_prime`). The divisor sequence `d6` (2, 3, 5 and then
  alternately adding 2 and 4) satisfies the hypotheses (`d6_trialDivisors`),
  and the runs on 25852 and 25849 are checked by `decide +kernel`. The variant
  `trialNoA2` without step A2 serves Exercise 2.
* Fermat's method: a representation `N = x^2 - y^2` gives the factorization
  `N = (x - y)(x + y)` (`fermat_factor`), and for odd `N` every factorization
  `N = u v` with `u ≤ v` comes from such a representation (`fermat_of_odd`).
  The search on 11111 is `fermat_11111`.
* Primality testing: Fermat's theorem `fermat_little` (from Mathlib's
  `Nat.ModEq.pow_card_sub_one_eq_one`), the Carmichael number 561
  (`Nat.isCarmichael_561` in Mathlib, and a direct kernel check
  `fermat_561`), and Algorithm P as the function `algP`. The theorem
  `algP_of_prime` shows that a prime always passes. The checks
  `algP_561`, `algP_2047` and `algP_F5` show that 561 fails base 2, that
  the composite 2047 passes base 2, and that `2^32 + 1` fails base 3, hence is
  composite (`not_prime_F5`). The bound that Algorithm P errs for fewer
  than a quarter of the bases is Exercise 22; it is checked here for
  `n < 100` (`wrong_lt_of_lt_100`).
* The order lemma behind the converse of Fermat's theorem
  (`pow_factorization_dvd_orderOf`): if `a^m = 1` and `a^(m/p) ≠ 1` for a
  prime `p ∣ m`, the full power of `p` in `m` divides the order of `a`.
  Lucas's test itself is Mathlib's `lucas_primality`.
* Pollard's rho method: the cycle detection lemma `floyd` (if `x_{μ+λ} = x_μ`
  with `λ > 0`, then `x_i = x_{2i}` for some `1 ≤ i ≤ μ + λ`), its form for
  any function on a finite type (`floyd_fintype`), and the fact that the
  sequence `x ↦ (x^2 + c) mod N` taken modulo a divisor `p` of `N` repeats
  within `p` steps (`rho_mod`, `rho_finds`).
* The Lucas-Lehmer test (Theorem L) in the form `lucasLehmer_iff`, from
  Mathlib's `lucas_lehmer_sufficiency` and
  `lucas_lehmer_necessity`, with a kernel check of all exponents
  below 128 (`mersenne_exponents_lt_128`).

Left out: the running time analyses (they rest on the distribution of the
largest prime factors and on probabilistic models), the continued fraction
method (Algorithm E), the quadratic sieve and other sieve methods, and the
general factoring and primality algorithms based on elliptic curves.
-/

namespace TAOCP.S4_5_4

/-! ## Algorithm A: trial division -/

/-- Algorithm A with fuel `f`, current value `n` and index `k`: the next
trial divisor is `d k`. Step A2 stops at `n = 1`, steps A3 to A5 divide out
`d k` when it divides `n`, step A6 moves to the next divisor while the
quotient is larger than the divisor, and step A7 outputs `n` as prime. -/
def trialAux (d : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, n, k =>
    if n = 1 then []
    else if n % d k = 0 then d k :: trialAux d f (n / d k) k
    else if d k < n / d k then trialAux d f n (k + 1)
    else [n]

/-- Algorithm A on input `N` with trial divisors `d 0, d 1, ...`. The fuel
`2 N` is enough (see `trialAux_eq`). -/
def trial (d : ℕ → ℕ) (N : ℕ) : List ℕ := trialAux d (2 * N) N 0

/-- The hypotheses on the trial divisors: an increasing sequence, starting at
2 or more, that contains every prime. -/
structure TrialDivisors (d : ℕ → ℕ) : Prop where
  mono : StrictMono d
  two_le : 2 ≤ d 0
  primes : ∀ p, p.Prime → ∃ k, d k = p

namespace TrialDivisors

variable {d : ℕ → ℕ}

theorem add_two_le (hd : TrialDivisors d) (k : ℕ) : k + 2 ≤ d k := by
  induction k with
  | zero => simpa using hd.two_le
  | succ k ih =>
    have := hd.mono (show k < k + 1 by omega)
    omega

theorem le_prime (hd : TrialDivisors d) {p : ℕ} (hp : p.Prime) : d 0 ≤ p := by
  obtain ⟨j, rfl⟩ := hd.primes p hp
  exact hd.mono.monotone (Nat.zero_le j)

theorem succ_le_of_lt (hd : TrialDivisors d) {p k : ℕ} (hp : p.Prime) (h : d k < p) :
    d (k + 1) ≤ p := by
  obtain ⟨j, rfl⟩ := hd.primes p hp
  have : k < j := hd.mono.lt_iff_lt.mp h
  exact hd.mono.monotone (by omega)

end TrialDivisors

/-- Correctness of Algorithm A: if `n > 0`, every prime factor of `n` is at
least `d k`, and the fuel is large enough, then the output is the list of
prime factors of `n`. -/
theorem trialAux_eq {d : ℕ → ℕ} (hd : TrialDivisors d) :
    ∀ f n k, 0 < n → (∀ p, p.Prime → p ∣ n → d k ≤ p) → 2 * n ≤ f + k →
      trialAux d f n k = n.primeFactorsList := by
  intro f
  induction f with
  | zero =>
    intro n k hn hp hf
    have h1 : n = 1 := by
      by_contra h1
      have h2 := hp _ (Nat.minFac_prime h1) (Nat.minFac_dvd n)
      have h3 := Nat.minFac_le hn
      have h4 := hd.add_two_le k
      omega
    subst h1
    simp [trialAux]
  | succ f ih =>
    intro n k hn hp hf
    have hk := hd.add_two_le k
    rw [trialAux]
    split_ifs with h1 h2 h3
    · subst h1
      simp
    · have hdvd : d k ∣ n := Nat.dvd_of_mod_eq_zero h2
      have hmin : n.minFac = d k := by
        apply le_antisymm (Nat.minFac_le_of_dvd (by omega) hdvd)
        exact hp _ (Nat.minFac_prime h1) (Nat.minFac_dvd n)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [Nat.primeFactorsList_add_two, hmin]
      congr 1
      have hq := Nat.div_mul_le_self (m + 2) (d k)
      have hq2 : (m + 2) / d k * 2 ≤ (m + 2) / d k * d k :=
        Nat.mul_le_mul_left _ (by omega)
      apply ih
      · exact Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      · intro p hpp hpd
        exact hp p hpp (Nat.dvd_trans hpd (Nat.div_dvd_of_dvd hdvd))
      · omega
    · apply ih n (k + 1) hn _ (by omega)
      intro p hpp hpd
      apply hd.succ_le_of_lt hpp
      rcases (hp p hpp hpd).lt_or_eq with h | h
      · exact h
      · subst h
        exact absurd (Nat.mod_eq_zero_of_dvd hpd) h2
    · have hprime : n.Prime := by
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self hn hnp
        have hge := hp _ (Nat.minFac_prime h1) (Nat.minFac_dvd n)
        have hne : n.minFac ≠ d k := by
          intro h
          exact h2 (Nat.mod_eq_zero_of_dvd (h ▸ Nat.minFac_dvd n))
        have hlt := Nat.lt_mul_div_succ n (show 0 < d k by omega)
        have hle : d k * (n / d k + 1) ≤ d k * (d k + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hge' : d k + 1 ≤ n.minFac := by omega
        nlinarith
      rw [Nat.primeFactorsList_prime hprime]

/-- Algorithm A returns the prime factors of `N`, in nondecreasing order. -/
theorem trial_eq {d : ℕ → ℕ} (hd : TrialDivisors d) {N : ℕ} (hN : 0 < N) :
    trial d N = N.primeFactorsList :=
  trialAux_eq hd _ _ _ hN (fun _ hp _ => hd.le_prime hp) (by omega)

/-- The product of the output of Algorithm A is `N`. -/
theorem trial_prod {d : ℕ → ℕ} (hd : TrialDivisors d) {N : ℕ} (hN : 0 < N) :
    (trial d N).prod = N := by
  rw [trial_eq hd hN]
  exact Nat.prod_primeFactorsList (by omega)

/-- Every number in the output of Algorithm A is prime. -/
theorem trial_prime {d : ℕ → ℕ} (hd : TrialDivisors d) {N : ℕ} (hN : 0 < N) :
    ∀ p ∈ trial d N, p.Prime := by
  rw [trial_eq hd hN]
  exact fun p hp => Nat.prime_of_mem_primeFactorsList hp

/-- The output of Algorithm A is in nondecreasing order. -/
theorem trial_sorted {d : ℕ → ℕ} (hd : TrialDivisors d) {N : ℕ} (hN : 0 < N) :
    (trial d N).SortedLE := by
  rw [trial_eq hd hN]
  exact Nat.primeFactorsList_sorted N

/-- The trial divisors 2, 3, 5, 7, 11, 13, 17, 19, 23, 25, ...: after 2 and 3,
the numbers congruent to 5 or 1 modulo 6, found by adding 2 and 4 in turn. -/
def d6 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | k + 2 => 6 * (k / 2) + 5 + 2 * (k % 2)

theorem d6_add_two (k : ℕ) : d6 (k + 2) = 6 * (k / 2) + 5 + 2 * (k % 2) := rfl

theorem d6_trialDivisors : TrialDivisors d6 where
  mono := by
    apply strictMono_nat_of_lt_succ
    intro k
    match k with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      rw [d6_add_two, show k + 2 + 1 = (k + 1) + 2 by omega, d6_add_two]
      omega
  two_le := le_refl 2
  primes := by
    intro p hp
    have h2 := hp.two_le
    by_cases hp2 : p = 2
    · exact ⟨0, hp2.symm⟩
    by_cases hp3 : p = 3
    · exact ⟨1, hp3.symm⟩
    have hodd : p % 2 = 1 := by
      by_contra h
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h | h <;> omega
    have hthree : p % 3 ≠ 0 := by
      intro h
      rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
    by_cases h5 : p % 6 = 5
    · refine ⟨2 * (p / 6) + 2, ?_⟩
      rw [d6_add_two]
      omega
    · refine ⟨(2 * (p / 6) - 1) + 2, ?_⟩
      rw [d6_add_two]
      omega

/-- The run of Algorithm A on 25852 with the divisors `d6`. -/
theorem trial_d6_25852 : trial d6 25852 = [2, 2, 23, 281] := by decide +kernel

/-- The run of Algorithm A on the prime 25849 with the divisors `d6`. -/
theorem trial_d6_25849 : trial d6 25849 = [25849] := by decide +kernel

/-- Algorithm A with step A2 removed (Exercise 2): after a division the loop
goes straight on to the next trial division, even when `n = 1`. -/
def trialNoA2Aux (d : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, n, k =>
    if n % d k = 0 then d k :: trialNoA2Aux d f (n / d k) k
    else if d k < n / d k then trialNoA2Aux d f n (k + 1)
    else [n]

/-- Algorithm A without step A2, on input `N`. -/
def trialNoA2 (d : ℕ → ℕ) (N : ℕ) : List ℕ := trialNoA2Aux d (2 * N) N 0

/-- Without step A2 the input 4 gives the spurious factor 1. -/
theorem trialNoA2_d6_4 : trialNoA2 d6 4 = [2, 2, 1] := by decide +kernel

/-! ## Fermat's method -/

/-- A representation `n = x^2 - y^2`, written `n + y^2 = x^2`, gives the
factorization `n = (x - y)(x + y)`. The subtraction `x - y` does not
truncate, since `y^2 ≤ x^2` forces `y ≤ x`. -/
theorem fermat_factor {n x y : ℕ} (h : n + y ^ 2 = x ^ 2) : n = (x - y) * (x + y) := by
  have hyx : y ≤ x := by
    by_contra hc
    have : x ^ 2 < y ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hyx
  rw [Nat.add_sub_cancel_left]
  nlinarith

/-- For odd `n`, every factorization `n = u v` with `u ≤ v` comes from
Fermat's method: `x = (u + v)/2` and `y = (v - u)/2` satisfy `u + y = x`,
`x + y = v` and `n + y^2 = x^2`. -/
theorem fermat_of_odd {n u v : ℕ} (hn : Odd n) (huv : n = u * v) (hle : u ≤ v) :
    ∃ x y, u + y = x ∧ x + y = v ∧ n + y ^ 2 = x ^ 2 := by
  subst huv
  obtain ⟨hu, hv⟩ := Nat.odd_mul.mp hn
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := Nat.exists_eq_add_of_le (by omega)
  exact ⟨2 * a + 1 + c, c, rfl, by ring, by ring⟩

/-- Fermat's method on 11111 (Exercise 5): the first `x` for which
`x^2 - 11111` is a square is 156, with `156^2 - 11111 = 115^2`, giving
`11111 = 41 · 271`. A solution of `11111 + y^2 = x^2` has `y < x`, so the
search over `y < x` is complete. -/
theorem fermat_11111 : 11111 + 115 ^ 2 = 156 ^ 2 ∧
    (∀ x < 156, ∀ y < x, 11111 + y ^ 2 ≠ x ^ 2) ∧ 156 - 115 = 41 ∧ 156 + 115 = 271 := by
  decide +kernel

/-! ## Primality testing -/

/-- Fermat's theorem, the basis of the primality tests: `a^(p-1) mod p = 1`
when the prime `p` does not divide `a`. The subtraction `p - 1` does not
truncate, as `p ≥ 2`. -/
theorem fermat_little {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) : a ^ (p - 1) % p = 1 := by
  have hc : a.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 ha).symm
  have := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at this
  exact this

/-- 561 is a Carmichael number (Mathlib's `Nat.isCarmichael_561`). -/
theorem carmichael_561 : Nat.IsCarmichael 561 := Nat.isCarmichael_561

/-- The Fermat test with any base prime to 561 does not detect that 561
is composite (checked by the kernel). -/
theorem fermat_561 : ∀ x < 561, Nat.Coprime x 561 → x ^ 560 % 561 = 1 := by
  decide +kernel

/-- Write `m = 2^k q` with `q` odd: `split2 f m = (k, q)` when `0 < m ≤ f`. -/
def split2 : ℕ → ℕ → ℕ × ℕ
  | 0, m => (0, m)
  | f + 1, m =>
    if m % 2 = 0 then ((split2 f (m / 2)).1 + 1, (split2 f (m / 2)).2) else (0, m)

theorem split2_spec : ∀ f m, 0 < m → m ≤ f →
    2 ^ (split2 f m).1 * (split2 f m).2 = m ∧ (split2 f m).2 % 2 = 1 := by
  intro f
  induction f with
  | zero => intro m hm hf; omega
  | succ f ih =>
    intro m hm hf
    rw [split2]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨?_, h2⟩
      rw [pow_succ, mul_assoc, mul_comm 2, ← mul_assoc, h1]
      omega
    · exact ⟨by simp, by omega⟩

/-- The loop of Algorithm P, steps P2 and P3. Here `y` is the current value
`x^(2^j q) mod n`, `first` says whether `j = 0`, and `r = k - 1 - j` counts
the squarings left. The result `true` means "probably prime". -/
def pLoop (n : ℕ) : ℕ → Bool → ℕ → Bool
  | 0, first, y => if y = n - 1 ∨ (y = 1 ∧ first = true) then true else false
  | r + 1, first, y =>
    if y = n - 1 ∨ (y = 1 ∧ first = true) then true
    else if y = 1 then false
    else pLoop n r false (y ^ 2 % n)

/-- Algorithm P on an odd `n > 2` with base `x`: write `n - 1 = 2^k q` with
`q` odd, start from `y = x^q mod n`, and run the loop. The answer `true`
means "probably prime" and `false` means "definitely composite". -/
def algP (n x : ℕ) : Bool :=
  let s := split2 (n - 1) (n - 1)
  pLoop n (s.1 - 1) true (x ^ s.2 % n)

/-- The square roots of 1 modulo a prime are 1 and -1. The subtraction
`n - 1` does not truncate, as `n ≥ 2`. -/
theorem sq_mod_prime {n y : ℕ} (hn : n.Prime) (hy : y < n) (h : y ^ 2 % n = 1) :
    y = 1 ∨ y = n - 1 := by
  have hn2 := hn.two_le
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := by
    refine ⟨y - 1, ?_⟩
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0
      simp at h
    · omega
  have hd : n ∣ z * (z + 2) := by
    refine ⟨(z + 1) ^ 2 / n, ?_⟩
    have := Nat.div_add_mod ((z + 1) ^ 2) n
    rw [h] at this
    nlinarith
  rcases (Nat.Prime.dvd_mul hn).mp hd with h1 | h1
  · left
    have := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
    omega
  · right
    have := Nat.le_of_dvd (by omega) h1
    omega

theorem pLoop_of_prime {n : ℕ} (hn : n.Prime) :
    ∀ r first y, y < n → y ^ (2 ^ (r + 1)) % n = 1 → (first = true ∨ y ≠ 1) →
      pLoop n r first y = true := by
  intro r
  induction r with
  | zero =>
    intro first y hy h hf
    rw [pLoop]
    split_ifs with h1
    · rfl
    · exfalso
      rcases sq_mod_prime hn hy (by simpa using h) with h2 | h2
      · rcases hf with hf | hf
        · exact h1 (Or.inr ⟨h2, hf⟩)
        · exact hf h2
      · exact h1 (Or.inl h2)
  | succ r ih =>
    intro first y hy h hf
    rw [pLoop]
    split_ifs with h1 h2
    · rfl
    · exfalso
      rcases hf with hf | hf
      · exact h1 (Or.inr ⟨h2, hf⟩)
      · exact hf h2
    · apply ih false _ (Nat.mod_lt _ hn.pos)
      · rw [← Nat.pow_mod, ← pow_mul, ← pow_succ']
        exact h
      · right
        intro h3
        rcases sq_mod_prime hn hy h3 with h4 | h4
        · exact h2 h4
        · exact h1 (Or.inl h4)

/-- Algorithm P is sound: an odd prime `n` passes for every base `x` that
it does not divide. -/
theorem algP_of_prime {n x : ℕ} (hn : n.Prime) (hn2 : n ≠ 2) (hx : ¬ n ∣ x) :
    algP n x = true := by
  have hodd : n % 2 = 1 := Nat.odd_iff.mp (hn.odd_of_ne_two hn2)
  have hn3 : 3 ≤ n := by have := hn.two_le; omega
  obtain ⟨h1, h2⟩ := split2_spec (n - 1) (n - 1) (by omega) le_rfl
  set k := (split2 (n - 1) (n - 1)).1
  set q := (split2 (n - 1) (n - 1)).2
  have hk : 1 ≤ k := by
    by_contra hk
    have : k = 0 := by omega
    rw [this, pow_zero, one_mul] at h1
    omega
  unfold algP
  apply pLoop_of_prime hn _ true _ (Nat.mod_lt _ hn.pos) _ (Or.inl rfl)
  rw [← Nat.pow_mod, ← pow_mul, Nat.sub_add_cancel hk, mul_comm, h1]
  exact fermat_little hn hx

/-- 561 fails Algorithm P with base 2. -/
theorem algP_561 : algP 561 2 = false := by decide +kernel

/-- 2047 = 23 · 89 is composite but passes Algorithm P with base 2: a
strong pseudoprime to base 2. -/
theorem algP_2047 : algP 2047 2 = true ∧ 2047 = 23 * 89 := by decide +kernel

/-- The Fermat number `2^32 + 1` fails Algorithm P with base 3. -/
theorem algP_F5 : algP (2 ^ 32 + 1) 3 = false := by decide +kernel

/-- Hence `2^32 + 1` is composite, with no factor in sight. -/
theorem not_prime_F5 : ¬ (2 ^ 32 + 1).Prime := by
  intro h
  have := algP_of_prime (x := 3) h (by norm_num) (by norm_num)
  rw [algP_F5] at this
  exact Bool.false_ne_true this

/-- The number of bases `x` with `1 < x < n` for which `n` passes
Algorithm P. -/
def liars (n : ℕ) : ℕ := ((Finset.Ioo 1 n).filter (fun x => algP n x = true)).card

/-- The bound of Exercise 22 for the odd composite numbers below 100: fewer
than a quarter of the bases `1 < x < n` let `n` pass. -/
theorem liars_lt_of_lt_100 : ∀ n < 100, Odd n → 1 < n → ¬ n.Prime → 4 * liars n + 2 < n := by
  have h : ∀ n < 100, n % 2 = 1 → 1 < n →
      ((List.range n).all (fun m => m ≤ 1 || n % m != 0) = true ∨ 4 * liars n + 2 < n) := by
    decide +kernel
  intro n hn hodd h1 hnp
  rcases h n hn (Nat.odd_iff.mp hodd) h1 with h2 | h2
  · exfalso
    apply hnp
    rw [Nat.prime_def_lt]
    refine ⟨h1, fun m hm hmn => ?_⟩
    have := List.all_eq_true.mp h2 m (List.mem_range.mpr hm)
    by_contra hm1
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      rw [zero_dvd_iff] at hmn
      omega
    · simp [Nat.mod_eq_zero_of_dvd hmn] at this
      omega
  · exact h2

/-- The number of bases `x` with `1 < x < n` for which Algorithm P gives the
wrong answer about `n`: "probably prime" for a composite `n`, or
"definitely composite" for a prime `n`. -/
def wrong (n : ℕ) : ℕ := ((Finset.Ioo 1 n).filter (fun x => algP n x ≠ decide n.Prime)).card

/-- Algorithm P never errs on an odd prime. -/
theorem wrong_of_prime {n : ℕ} (hn : n.Prime) (hn2 : n ≠ 2) : wrong n = 0 := by
  unfold wrong
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  rw [Finset.mem_Ioo] at hx
  rw [algP_of_prime hn hn2 (Nat.not_dvd_of_pos_of_lt (by omega) hx.2), decide_eq_true hn]
  simp

/-- On a composite `n`, the wrong answers are the passing bases. -/
theorem wrong_of_not_prime {n : ℕ} (hn : ¬ n.Prime) : wrong n = liars n := by
  unfold wrong liars
  congr 1
  apply Finset.filter_congr
  intro x _
  rw [decide_eq_false hn]
  simp

/-- The bound of Exercise 22 for odd `n` with `3 ≤ n < 100`. -/
theorem wrong_lt_of_lt_100 : ∀ n < 100, Odd n → 3 ≤ n → 4 * wrong n + 2 < n := by
  intro n hn hodd h3
  by_cases hp : n.Prime
  · rw [wrong_of_prime hp (by have := Nat.odd_iff.mp hodd; omega)]
    omega
  · rw [wrong_of_not_prime hp]
    exact liars_lt_of_lt_100 n hn hodd (by omega) hp

/-! ## Orders and the converse of Fermat's theorem

The tests of Exercises 10 and 26 rest on one fact: if `a^m = 1` but
`a^(m/p) ≠ 1` for a prime `p` dividing `m`, then the order of `a` is divisible
by the full power of `p` in `m`. Lucas's converse of Fermat's theorem is
Mathlib's `lucas_primality`. -/

/-- If `o ∣ m` but `o ∤ m/p` for a prime `p ∣ m`, then `p^e ∣ o`, where `p^e`
is the power of `p` in `m`. -/
theorem prime_pow_dvd_of_not_dvd_div {o m p : ℕ} (hp : p.Prime) (hpm : p ∣ m) (hm : m ≠ 0)
    (h1 : o ∣ m) (h2 : ¬ o ∣ m / p) : p ^ m.factorization p ∣ o := by
  have ho : o ≠ 0 := by
    rintro rfl
    exact hm (zero_dvd_iff.mp h1)
  rw [hp.pow_dvd_iff_le_factorization ho]
  by_contra hlt
  rw [not_le] at hlt
  apply h2
  have hmp : m / p ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpm) hp.pos).ne'
  rw [← Nat.factorization_le_iff_dvd ho hmp, Finsupp.le_def]
  intro r
  have hle := Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd ho hm).mpr h1) r
  rw [Nat.factorization_div hpm, hp.factorization, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with hr
  · subst hr
    omega
  · omega

/-- `f ∣ g` as soon as `p^e ∣ g` for each prime power `p^e` exactly dividing
`f`. -/
theorem dvd_of_forall_prime_pow {f g : ℕ} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ∀ p, p.Prime → p ∣ f → p ^ f.factorization p ∣ g) : f ∣ g := by
  rw [← Nat.factorization_le_iff_dvd hf hg, Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · by_cases hpf : p ∣ f
    · exact (hp.pow_dvd_iff_le_factorization hg).mp (h p hp hpf)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpf]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime f hp]
    exact Nat.zero_le _

/-- In a monoid, if `a^m = 1` and `a^(m/p) ≠ 1` for a prime `p ∣ m`, then the
full power of `p` in `m` divides the order of `a`. -/
theorem pow_factorization_dvd_orderOf {G : Type*} [Monoid G] {a : G} {m p : ℕ} (hp : p.Prime)
    (hpm : p ∣ m) (hm : m ≠ 0) (h1 : a ^ m = 1) (h2 : a ^ (m / p) ≠ 1) :
    p ^ m.factorization p ∣ orderOf a :=
  prime_pow_dvd_of_not_dvd_div hp hpm hm (orderOf_dvd_of_pow_eq_one h1)
    (fun h => h2 (orderOf_dvd_iff_pow_eq_one.mp h))

/-! ## Pollard's rho method and cycle detection -/

section Floyd

variable {α : Type*} (f : α → α)

/-- Once `x_{μ+λ} = x_μ`, the sequence repeats with period `λ` from index `μ`
on. -/
theorem iterate_period {x : α} {μ l : ℕ} (h : f^[μ + l] x = f^[μ] x) :
    ∀ m n, μ ≤ n → f^[n + m * l] x = f^[n] x := by
  have h1 : ∀ n, μ ≤ n → f^[n + l] x = f^[n] x := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show μ + d + l = d + (μ + l) by omega, Function.iterate_add_apply, h,
      ← Function.iterate_add_apply, Nat.add_comm d]
  intro m
  induction m with
  | zero => intro n _; rw [Nat.zero_mul, Nat.add_zero]
  | succ m ih =>
    intro n hn
    rw [show n + (m + 1) * l = (n + m * l) + l by ring, h1 _ (by omega), ih n hn]

/-- Floyd's cycle detection lemma: if `x_{μ+λ} = x_μ` with `λ > 0`, then
`x_i = x_{2i}` for some `i` with `1 ≤ i ≤ μ + λ`. -/
theorem floyd {x : α} {μ l : ℕ} (hl : 0 < l) (h : f^[μ + l] x = f^[μ] x) :
    ∃ i, 1 ≤ i ∧ i ≤ μ + l ∧ f^[i] x = f^[2 * i] x := by
  refine ⟨l * (μ / l + 1), ?_, ?_, ?_⟩
  · exact Nat.mul_pos hl (Nat.succ_pos _)
  · have := Nat.mul_div_le μ l
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · have hμ := Nat.lt_mul_div_succ μ hl
    rw [show 2 * (l * (μ / l + 1)) = l * (μ / l + 1) + (μ / l + 1) * l by ring,
      iterate_period f h _ _ hμ.le]

/-- Floyd's lemma for any function on a finite type: `x_i = x_{2i}` for some
`i` between 1 and the number of elements. -/
theorem floyd_fintype [Fintype α] (x : α) :
    ∃ i, 1 ≤ i ∧ i ≤ Fintype.card α ∧ f^[i] x = f^[2 * i] x := by
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) => f^[i] x) (by simp)
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hab) with h | h
  · obtain ⟨i, h1, h2, h3⟩ := floyd f (μ := a) (l := b - a) (by omega)
      (by rw [Nat.add_sub_cancel' h.le]; exact he.symm)
    exact ⟨i, h1, by have := b.isLt; omega, h3⟩
  · obtain ⟨i, h1, h2, h3⟩ := floyd f (μ := b) (l := a - b) (by omega)
      (by rw [Nat.add_sub_cancel' h.le]; exact he)
    exact ⟨i, h1, by have := a.isLt; omega, h3⟩

/-- Floyd's lemma for a map of `{0, ..., p - 1}` into itself, started inside. -/
theorem floyd_lt {g : ℕ → ℕ} {p : ℕ} (hg : ∀ y < p, g y < p) {x : ℕ} (hx : x < p) :
    ∃ i, 1 ≤ i ∧ i ≤ p ∧ g^[i] x = g^[2 * i] x := by
  have hlt : ∀ i, g^[i] x < p := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply']; exact hg _ ih
  obtain ⟨a, ha, b, hb, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (p + 1)) (t := Finset.range p) (f := fun i => g^[i] x) (by simp)
    (fun i _ => Finset.mem_range.mpr (hlt i))
  rw [Finset.mem_range] at ha hb
  rcases lt_or_gt_of_ne hab with h | h
  · obtain ⟨i, h1, h2, h3⟩ := floyd g (μ := a) (l := b - a) (by omega)
      (by rw [Nat.add_sub_cancel' h.le]; exact he.symm)
    exact ⟨i, h1, by omega, h3⟩
  · obtain ⟨i, h1, h2, h3⟩ := floyd g (μ := b) (l := a - b) (by omega)
      (by rw [Nat.add_sub_cancel' h.le]; exact he)
    exact ⟨i, h1, by omega, h3⟩

end Floyd

/-- The sequence `x_{m+1} = (x_m^2 + c) mod N`, reduced modulo a divisor `p`
of `N`, follows the same rule modulo `p`. -/
theorem rho_mod {N p c : ℕ} (hp : p ∣ N) (x : ℕ) :
    ∀ m, (fun y => (y ^ 2 + c) % N)^[m] x % p = (fun y => (y ^ 2 + c) % p)^[m] (x % p) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rw [Nat.mod_mod_of_dvd _ hp, Nat.add_mod, Nat.pow_mod]
    conv_rhs => rw [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]

/-- Pollard's rho method finds the divisor `p` of `N` within `p` steps: for
some `1 ≤ i ≤ p`, `p` divides the difference of `x_i` and `x_{2i}`. -/
theorem rho_finds {N p c : ℕ} (hp : p ∣ N) (hp0 : 0 < p) (x : ℕ) :
    ∃ i, 1 ≤ i ∧ i ≤ p ∧ (fun y => (y ^ 2 + c) % N)^[i] x % p =
      (fun y => (y ^ 2 + c) % N)^[2 * i] x % p := by
  obtain ⟨i, h1, h2, h3⟩ := floyd_lt (g := fun y => (y ^ 2 + c) % p)
    (fun y _ => Nat.mod_lt _ hp0) (Nat.mod_lt x hp0)
  exact ⟨i, h1, h2, by rw [rho_mod hp, rho_mod hp, h3]⟩

/-! ## The Lucas-Lehmer test -/

/-- Theorem L (Lucas and Lehmer): for `p ≥ 3`, `2^p - 1` is prime if and only
if the sequence `L_0 = 4`, `L_{n+1} = (L_n^2 - 2) mod (2^p - 1)` has
`L_{p-2} = 0`. The sequence is Mathlib's `LucasLehmer.norm_num_ext.sModNat`,
where `L_{n+1}` is computed as `(L_n^2 + (2^p - 1) - 2) mod (2^p - 1)` to
avoid negative numbers. The subtractions do not truncate, as `p ≥ 3`. -/
theorem lucasLehmer_iff {p : ℕ} (hp : 3 ≤ p) :
    (2 ^ p - 1).Prime ↔ LucasLehmer.norm_num_ext.sModNat (2 ^ p - 1) (p - 2) = 0 := by
  have h := LucasLehmer.norm_num_ext.sModNat_eq_sMod p (p - 2) (by omega)
  have e : LucasLehmer.norm_num_ext.sModNat (2 ^ p - 1) (p - 2) = 0 ↔
      LucasLehmer.sMod p (p - 2) = 0 := by
    rw [← h]
    exact_mod_cast Iff.rfl
  rw [e, ← LucasLehmer.residue_eq_zero_iff_sMod_eq_zero p (by omega)]
  exact ⟨lucas_lehmer_necessity p hp, lucas_lehmer_sufficiency p (by omega)⟩

/-- The Mersenne primes `2^p - 1` with `3 ≤ p < 128`, found by the
Lucas-Lehmer test in the kernel. -/
theorem mersenne_exponents_lt_128 : ∀ p < 128, 3 ≤ p →
    ((2 ^ p - 1).Prime ↔ p ∈ [3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127]) := by
  have h : ∀ p < 128, 3 ≤ p → (LucasLehmer.norm_num_ext.sModNat (2 ^ p - 1) (p - 2) = 0 ↔
      p ∈ [3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127]) := by
    decide +kernel
  intro p hp h3
  rw [lucasLehmer_iff h3]
  exact h p hp h3

end TAOCP.S4_5_4
