# Changelog

All changes that a user can see are in this file. The format follows Keep a Changelog, and the versions follow Semantic Versioning.

## Unreleased

### Added

- Section 4.2.3 (double-precision calculations) in `TAOCP/V2/S4_2_3.lean`, on the model of Sections 4.2.1 and 4.2.2: truncation toward zero to `p` digits, double-precision numbers as pairs `(u_m, u_l)` with value `u_m + u_l`, the exact split of a `2n`-digit number and of a product of two words into high and low words, the exact rounding error of a product (2Product) and the pair of Theorem 4.2.2C (2Sum); Program A with relative error at most `b - 1` and below `b ^ (1 - P)` with a guard digit; Program M with relative error below `3 b ^ (1 - P)`, below `(b + 2) b ^ (-P)` with the vertical line moved, at most two units below the truncated exact product, and unaffected by a stale low byte; decimal worst cases checked by `decide +kernel`.
- Statements of exercises 4.2.3-1, 2, 3, 7 and 8 in `TAOCP/Problems/S4_2_3/`, with solutions of all of them in `TAOCP/Solutions/S4_2_3/` (the division part of 7 is left out).
- Section 3.1 (introduction) in `TAOCP/V2/S3_1.lean`: the preperiod `μ` and the period `λ` of `X_{n+1} = f(X_n)` through `Function.periodicPts` and `Function.minimalPeriod`, with `μ + λ ≤ m` for a sequence in a set of `m` elements, the uniqueness of the pair and the rule for `X_i = X_j`; Floyd's test `X_n = X_{2n}` and Brent's test `X_n = X_{ℓ(n)-1}` with the least `n` of each, and the algorithms of exercises 6(c) and 7(b) proved correct; the middle-square method with the examples of the text, the two-digit case and the decay to zero; Algorithm K step by step, with Table 1 and Fluhrer's fixed point and 3-cycle checked by `decide +kernel`; the count `(m - 1) ^ m` of maps without fixed points and its limit `e⁻¹`.
- Statements of exercises 3.1-2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15 and 21 in `TAOCP/Problems/S3_1/`, with solutions of 3, 4, 5, 6, 7, 8, 9, 10, 15 and 21 in `TAOCP/Solutions/S3_1/`.
- Section 4.2.4 (distribution of floating point numbers) in `TAOCP/V2/S4_2_4.lean`: the fraction part and leading digit in base `b`, Eq. (1), the digit probabilities `log_b (1 + 1/d)` summing to `1`; the logarithmic law for probability measures, equivalent to a uniform `(log_b x) mod 1`, invariant under scaling, and the only scale-invariant law (no continuity assumed); products with an independent factor and reciprocals; leading-digit counts of `2 ^ n`, `n!` and `F_n` checked by `decide +kernel`; `log₁₀ 2` irrational and every digit block leading some power of `2`.
- Statements of exercises 4.2.4-3, 4, 5, 6, 7, 9, 11, 13, 16, 17, 18 and 19 in `TAOCP/Problems/S4_2_4/`, with solutions of 3, 4, 5, 6, 7, 9, 11 and 13 in `TAOCP/Solutions/S4_2_4/`.
- Section 4.3.2 (modular arithmetic) in `TAOCP/V2/S4_3_2.lean`: Theorem C for any window `a ≤ u < a + m`, with uniqueness, the constants `M_j` of (7) and formula (9), and the bijection from `[0, m)` onto the product of the residue ranges, linked to Mathlib's `ZMod.prodEquivPi` so that componentwise `+`, `-` and `×` agree with the operations modulo `m`; formulas (11) and (12); the operations `⊕`, `⊗`, `⊖` modulo `2^e - 1` with the gcd rule (19) and the five 32-bit moduli checked by `decide +kernel`; the greedy moduli (13); Garner's mixed-radix conversion (24), (25) proved to satisfy (26) and to recover `u`, with the example `512` checked by `decide +kernel`; Theorem S (Szabó) on sign detection.
- Statements of exercises 4.3.2-1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12 and 13 in `TAOCP/Problems/S4_3_2/`, with solutions of all of them in `TAOCP/Solutions/S4_3_2/`.
- Section 4.5.4 (factoring into primes) in `TAOCP/V2/S4_5_4.lean`: Algorithm A (trial division) for any increasing sequence of trial divisors that contains every prime, proved to return the sorted prime factorization, with the text's example `25852 = 2 · 2 · 23 · 281` and the prime `25849` checked by `decide +kernel`; Fermat's method in both directions, with the search for `11111 = 41 · 271`; Algorithm P (the strong pseudoprime test) proved never to reject a prime, with 561 (a Carmichael number), the strong pseudoprime 2047 and `2^32 + 1` checked by `decide +kernel`, and the bound of one wrong base in four checked for odd `n < 100`; the order lemma behind Lucas's converse of Fermat's theorem; Floyd's cycle lemma for any function on a finite set and the reduction modulo `p` behind Pollard's rho method; the Lucas-Lehmer test from Mathlib with the Mersenne exponents below 128 checked.
- Statements of exercises 4.5.4-1, 2, 3, 5, 6, 9, 10, 19, 22, 24, 26, 29 and 35 in `TAOCP/Problems/S4_5_4/`, with solutions of 1, 2, 3, 5, 6, 9, 10, 19, 26 and 35 in `TAOCP/Solutions/S4_5_4/` and a special case of 22 in the section file.
- Section 4.2.2 (accuracy of floating point arithmetic) in `TAOCP/V2/S4_2_2.lean`, on the model of Section 4.2.1: `p`-digit floating point numbers as `m b ^ j` with `|m| < b ^ p`, rounding as the nearest floating point number and its monotonicity (11); the laws (5), (6) and (8) of `⊕` with the matching laws of `⊗` and `⊘`, and the relative error of `⊖`; Lemma T, Theorem A, Theorem B with the relations (46) and Dekker's Theorem C for `b ≤ 3`, with the exact subtraction of nearby numbers; the relations `≺ ∼ ≻ ≈` of (21) to (24) with (25), (26), (28), (33) and (34); decimal examples where the associative and distributive laws and Theorem C fail, and the example after Theorem D, checked by `decide +kernel`.
- Statements of exercises 4.2.2-1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13 and 15 in `TAOCP/Problems/S4_2_2/`, with solutions of all of them in `TAOCP/Solutions/S4_2_2/`.
- Section 3.3.4 (the spectral test) in `TAOCP/V2/S3_3_4.lean`: the integer solutions of congruence (15) and `ν_t` as the least length of a nonzero solution, with `ν_{t+1} ≤ ν_t` and `ν_1 = m`; the lattice `L₀` of a generator, the families of parallel hyperplanes that cover it (exactly the integer solutions of (15)) and `1/ν_t` as the largest distance between neighbouring hyperplanes; Gauss reduction in two dimensions with `ν_2²` as the length of its first vector, all 21 values of `ν_2²` in Table 1 checked by `decide +kernel`; Hermite's bound `3 ν_2⁴ ≤ 4 m²`; the figure of merit `μ_t` with its values for `t ≤ 3` and `μ_2 ≤ π (4/3)^{1/2}`; a box search that checks `ν_3` to `ν_6` for line 5 of Table 1, Exercise 14 and two generators of potency 2; steps S1 to S3 of Algorithm S, checked against Table 1.
- Statements of exercises 3.3.4-1, 2, 3, 4, 5, 8, 9, 10, 13, 14 and 15 in `TAOCP/Problems/S3_3_4/`, with solutions of 1, 4, 8, 10, 13 and 14 in `TAOCP/Solutions/S3_3_4/`.
- Section 4.2.1 (single-precision calculations) in `TAOCP/V2/S4_2_1.lean`: base `b`, `p`-digit floating point numbers over any ordered field with a floor, rounding to the nearest integer with the tie rule of step N5, `round(x)` with the error bound `|round(x) - x| ≤ (1/2) b ^ (1 - p) |x|` (strict for `x ≠ 0`) and its relative form, normalized results and uniqueness of the normalized representation; the operations `⊕ ⊖ ⊗ ⊘` as rounded exact results with the commutative laws and decimal examples with `p = 3` where the associative laws fail, checked by `decide +kernel`; Algorithm N with a fuelled scaling loop, Algorithm A and Algorithm M for products and quotients on pairs `(e, f)`, proved to give the rounded exact result and a normalized fraction, with the bounds (9) and Smith's complex division.
- Statements of exercises 4.2.1-1, 2, 3, 4, 5, 8, 9, 10, 11, 12 and 16 in `TAOCP/Problems/S4_2_1/`, with solutions of all but 5 in `TAOCP/Solutions/S4_2_1/`.
- Section 3.3.3 (theoretical tests) in `TAOCP/V2/S3_3_3.lean`: the sawtooth function and the generalized Dedekind sum `σ(h, k, c)` with its symmetries, the value at `c = 0` through `s(h, k)`, the formula for `s(h, k)` by residues and the reciprocity law, with small cases checked by `decide +kernel`; Theorem P for a full-period sequence (the counts of descents and rises in a period) checked for `m < 13`; the serial correlation over a full period and Eq. (17) for `c ≠ 0`.
- Statements of exercises 3.3.3-1, 3, 4, 5, 10, 11, 12, 14, 21 and 22 in `TAOCP/Problems/S3_3_3/`, with solutions of 1, 3, 4, 5, 10 and 12 in `TAOCP/Solutions/S3_3_3/`.
- Section 3.2.2 (other methods) in `TAOCP/V2/S3_2_2.lean`: period lengths of eventually periodic sequences and of orbits; the full-period conditions for quadratic congruential sequences (exercise 8, both directions) and Coveyou's period `2^(e-2)`; periodicity of linear recurrences from a divisibility `P ∣ X^l - 1` of polynomials over a ring, with lagged Fibonacci and shift-register cases modulo 2 and 8 checked by `decide +kernel`; the sum or difference of two sequences with coprime period lengths; the inversive generator with kernel-checked counts and period lengths.
- Statements of exercises 3.2.2-2, 7, 8, 9, 10, 13, 24, 32, 34, 35 and 36 in `TAOCP/Problems/S3_2_2/`, with solutions of 2, 8, 9, 13 and 32 in `TAOCP/Solutions/S3_2_2/` and special cases of 7, 10, 35 and 36 in the section file.
- Section 3.3.1 (general test procedures) in `TAOCP/V2/S3_3_1.lean`: the chi-square statistic with formula (8), the normalized deviations and the relation (19), and the dice example and experiments (9) checked by `decide +kernel` together with the exact percentage points for two categories; the binomial law, mean and variance of the counts for independent observations with a finite distribution; the Kolmogorov-Smirnov statistics by the suprema (11) and by the maxima (13) on the sorted sample, proved equal for a monotone continuous distribution function.
- Statements of exercises 3.3.1-2, 3, 4, 5, 6, 7, 10, 11, 13 and 23 in `TAOCP/Problems/S3_3_1/`, with solutions of all of them in `TAOCP/Solutions/S3_3_1/`.
- Section 6.5 (retrieval on secondary keys) in `TAOCP/V3/S6_5.lean`: the counts of basic queries (`3 ^ m` in all, `C(m, t) 2 ^ t` with `t` specified bits, `2 ^ m` inclusive, `2 ^ m` through each record), combinatorial hashing with the mean `L(t)` of a composite function (exercise 6) and of a hash given by a table of patterns, tables (13) and (15) checked by `decide +kernel` with the means of (14), Steiner systems with the counts of blocks and condition (17), the designs (16) and (18) with the Pfeffernuesse example, the lines of `F ^ n` as Steiner systems, the superimposed codes of Table 2, and the partial-match recurrence, closed form and bound for a perfectly balanced k-d tree.
- Statements of exercises 6.5-1, 2, 3, 6 to 13, 16, 18 and 19 in `TAOCP/Problems/S6_5/`, with solutions of 3, 6, 7, 9, 13 and 16 in `TAOCP/Solutions/S6_5/` and special cases of 2, 10, 11 and 18 in the section file.
- Section 3.4.1 (numerical distributions) in `TAOCP/V2/S3_4_1.lean`: exact counts for `⌊k X / m⌋` and `X mod k` and the low bit of a linear congruential sequence; Walker's alias method with the existence of alias tables for every finite distribution and a table for two dice checked by `decide +kernel`; the inverse transform by cumulative sums and by the generalized inverse of any distribution function; the radius and acceptance probability `π / 4` of the polar method, the rejection method for a finite proposal law, and the law of `max` and `min` of independent variables; `-μ ln U` as Mathlib's exponential law with its tail, memorylessness and mean; `⌈ln U / ln(1 - p)⌉` as a geometric deviate with the distribution function, generating function, mean and variance of the geometric law; chains of `or` and `and` on fair bits.
- Statements of exercises 3.4.1-1, 2, 3, 4, 7, 8, 14, 17, 18, 25, 26 and 31 (part a) in `TAOCP/Problems/S3_4_1/`, with solutions of all of them in `TAOCP/Solutions/S3_4_1/`.

## v0.0.20 - 2026-12-10

### Added

- Section 3.3.2 (empirical tests) in `TAOCP/V2/S3_3_2.lean`: the exact category counts behind the poker, coupon collector's (in the general form of exercise 9), gap, permutation, run, maximum-of-`t`, collision and serial tests, with the run test means (14) and (17) from a general count of permutations that are increasing on two blocks; the negative binomial waiting time with its mean and variance; the serial correlation coefficient and the correlation (24) with Lagrange's identity; the coupon segments, the runs and Algorithm P of the exercises as list functions checked on the text's data by `decide +kernel`.
- Statements of exercises 3.3.2-2, 3, 4, 7, 9, 11, 13, 14, 15, 16, 17, 18, 21, 22 and 32 in `TAOCP/Problems/S3_3_2/`, with solutions of all but 22 in `TAOCP/Solutions/S3_3_2/`.
- Section 5.4.5 (the oscillating sort) in `TAOCP/V3/S5_4_5.lean`: tapes as stacks of runs with directions and dummy runs, Sobel's method with the invariant of the run sizes and directions on every tape, `⌈log_P S⌉ + 1` passes and the counts of writes and merges with their closed form, the text's example for five tapes checked by `decide +kernel`, the iterative form of exercise 1, the ending of exercise 2, and Algorithm B (Bencher's criss-cross merge) as a machine with fuel, checked against the text's chart and the cost `12` for five runs.
- Statements of exercises 5.4.5-1 to 5 in `TAOCP/Problems/S5_4_5/`, with solutions of 1 and 3 in `TAOCP/Solutions/S5_4_5/` and special cases of 2, 4 and 5 in the section file.
- Section 4.6.2 (factorization of polynomials) in `TAOCP/V2/S4_6_2.lean`: repeated factors divide `gcd(u, u')`, and over a perfect field `gcd(u, u') = 1` exactly for squarefree `u`, with the `p`-th power case `u' = 0` modulo `p`; Berlekamp's identities `x^p - x = ∏ (x - s)` and `v^p - v = ∏ (v - s)`, the subalgebra of solutions of `v^p ≡ v (mod u)` and the splitting `u = ∏ gcd(u, v - s)`; distinct-degree factorization from `x^(p^d) - x` as the product of the monic irreducibles of degree dividing `d`, with the irreducibility test; the count of monic irreducibles by Möbius inversion; coefficient-list arithmetic with kernel-checked examples, including the factorization (19) modulo 13. Statements of exercises 2, 3, 4, 6, 7, 10, 11, 16, 17, 25 and 33 in `TAOCP/Problems/S4_6_2/`, with solutions of all but exercise 2 in `TAOCP/Solutions/S4_6_2/`.

## v0.0.19 - 2026-12-09

### Added

- Section 5.4.4 (reading tape backwards) in `TAOCP/V3/S5_4_4.lean`: runs of keys with a direction, the backward merge that turns runs of one direction into a run of the other with the same keys, merge patterns of `(T - 1)`-way merges on tapes as stacks of run directions with Gilstad's principle and the run count, the distribution (1) for read-backward polyphase with its sums, parities and the even number of merges that gives an ascending result, the columns of exercise 2, and the examples of the section (balanced, cascade, polyphase on 13 runs, the pattern of exercise 7) and the table checked by `decide +kernel`.
- Statements and solutions of exercises 5.4.4-2, 3, 11 and 17(a) in `TAOCP/Problems/S5_4_4/` and `TAOCP/Solutions/S5_4_4/`.
- Section 5.4.3 (the cascade merge) in `TAOCP/V3/S5_4_3.lean`: the perfect cascade distributions with the decrease along the tapes, the matrix `Q` of exercise 6 and its powers, the tables for three to six tapes, the exact linear recurrences of the first-tape counts for `P = 2` to `6`, the identity of exercise 5 and the pass totals, the saving of exercise 7, and the agreement with the polyphase distributions for three tapes.
- Statements and solutions of exercises 5.4.3-5, 6 and 7 in `TAOCP/Problems/S5_4_3/` and `TAOCP/Solutions/S5_4_3/`.
- Section 4.7 (manipulation of power series) in `TAOCP/V2/S4_7.lean`: power series as lists of their first `n` coefficients, with online rules for multiplication (2) and for division by a series with nonzero constant term (3) proved against Mathlib's `PowerSeries`; Euler's rule (9) for `V^α` derived from `W' V = α W V'` and proved for natural powers, rational roots and their inverses; the reversion of `z = t - t²` as the Catalan series, its uniqueness, its agreement with `substInvOfIsUnit`, and Lagrange's formula (12) for it. Statements of exercises 1, 2, 3, 4, 5, 6, 7, 9 and 27 in `TAOCP/Problems/S4_7/`, with solutions of all but exercise 7 in `TAOCP/Solutions/S4_7/` (its case `m = 2` is in the section file).
- Section 4.6.4 (evaluation of polynomials) in `TAOCP/V2/S4_6_4.lean`: Horner's rule on coefficient lists with its agreement with `Polynomial.eval` and its exact cost of `n` multiplications and `n` additions; the second-order rule, odd polynomials and the two-variable rule with their counts; repeated synthetic division as the Taylor shift (Hasse derivatives) with its cost and the Shaw and Traub scaling; straight-line schemes of Motzkin, of formulas (11) and (12) and of Pan for degrees 4 to 6 with their counts and existence of the adapted coefficients over the reals; the complex-point scheme (3); the repeated addition (5). Statements of exercises 1, 2, 3 and 5 in `TAOCP/Problems/S4_6_4/`, with solutions in `TAOCP/Solutions/S4_6_4/`.

## v0.0.18 - 2026-12-09

## v0.0.17 - 2026-12-09

### Added

- Section 4.1 (positional number systems) in `TAOCP/V2/S4_1.lean`: digit lists over a commutative ring with a general uniqueness theorem and a general existence theorem by a decreasing measure; unique representations in radix `b` (from `Nat.digits`), in radix `-b` and radix `-2`, in balanced ternary, and of Gaussian integers in radix `i - 1`; the sign of a balanced ternary number, Eq. (5) for finitely many digits, mixed radix and factorial numbers, and fractions through `Real.ofDigits`. Statements of exercises 1, 3, 5, 8, 9, 13, 14, 17, 19, 27 and 28 in `TAOCP/Problems/S4_1/`, with solutions in `TAOCP/Solutions/S4_1/`.

## v0.0.16 - 2026-12-03

### Added

- Section 4.6.1 (division of polynomials) in `TAOCP/V2/S4_6_1.lean`: Algorithm D on coefficient lists with `u = q v + r`, `deg r < deg v`, uniqueness, agreement with Mathlib, and the exact cost `(m - n + 1)(n + 1)`; Algorithm R with `l(v)^(m-n+1) u = q v + r`; Euclid's algorithm over a field as a gcd. Statements and solutions of exercises 1, 2, 7, 8 and 10 in `TAOCP/Problems/S4_6_1/` and `TAOCP/Solutions/S4_6_1/`.

## v0.0.15 - 2026-12-02

### Added

- Section 5.4.2 (the polyphase merge) in `TAOCP/V3/S5_4_2.lean`: the generalized Fibonacci numbers of order `p` with their recurrence and `gfib 2 = Nat.fib`, the perfect distributions as sums of consecutive generalized Fibonacci numbers with tables checked by `decide`, the polyphase merge as an operation on run counts (one phase takes level `n + 1` to level `n`, and `n` phases leave one run), the final tape, the order of the dummy-run counts, the generating functions for six tapes, the matrix of exercise 12, the parity rule, and the count of ordered sums with parts at most `p`.
- Statements and solutions of exercises 5.4.2-4, 8, 12 and 13 in `TAOCP/Problems/S5_4_2/` and `TAOCP/Solutions/S5_4_2/`.
- Section 3.2.1.1 (choice of modulus) in `TAOCP/V2/S3_2_1_1.lean`: the sequence modulo a divisor of `m` as a congruential sequence and the alternating low bit, the reductions modulo `w + 1` and `w - 1` from the digit split with the conditional corrections of the programs proved exact, the method of exercise 9 for `a * x mod m` without overflow with both terms below `m`, and the decimal word rotations of exercise 12. Statement and solution of exercise 3.2.1.1-9 in `TAOCP/Problems/S3_2_1_1/` and `TAOCP/Solutions/S3_2_1_1/`.
- Section 3.2.1.3 (potency) in `TAOCP/V2/S3_2_1_3.lean`: the potency of a multiplier, its existence and the bound by the largest exponent in `m`, the exact value `max ⌈e_p / v_p(b)⌉`, the binomial form of the geometric sum and the expansion of the sequence cut off after `s` terms, the inverse of the multiplier, and the potency `⌈e / k⌉` of `2 ^ k + 1` modulo `2 ^ e` with the cases of the text for `2 ^ 35`.
- Statements and solutions of exercises 3.2.1.3-1, 2, 3, 4, 5 and 7 in `TAOCP/Problems/S3_2_1_3/` and `TAOCP/Solutions/S3_2_1_3/`.
- Section 5.3.4 (networks for sorting) in `TAOCP/V3/S5_3_4.lean`: comparator networks as lists of pairs with a clean evaluation, the zero-one principle with a full proof (and a version for classes of inputs), Batcher's odd-even merge and sorting networks proved correct with the exact sizes `t * 2 ^ t + 1` and `(t ^ 2 + 4) 2 ^ t = 4 c + 4 + t 2 ^ t`, the networks of 4 and 5 lines checked on all zero-one inputs, the bound `n ! <= 2 ^ c` and `Ŝ(n) >= ⌈lg n !⌉`, and `Ŝ(n)` for `n <= 4`. Statements and solutions of exercises 5.3.4-12, 15, 21 and 35.
- Section 6.2.4 (multiway trees) in `TAOCP/V3/S6_2_4.lean`: B-trees of order `m` as a level-indexed type, so that all leaves lie on one level, with the invariants on the number of children; the leaf count `N + 1`, the height bound `N + 1 ≥ 2 ⌈m/2⌉^(l-1)` and `l ≤ 1 + log_{⌈m/2⌉} ((N+1)/2)`, the upper bound `m^h` on the leaves and the bounds on the number of pages; search proved correct; insertion with node splitting proved to keep the B-tree invariants and the symmetric order and to add exactly the new key.
- Statement of exercise 6.2.4-1 in `TAOCP/Problems/S6_2_4/` and its solution in `TAOCP/Solutions/S6_2_4/`: inserting 613 into the tree of Figure 30.
- Section 4.3.3 (how fast can we multiply?) in `TAOCP/V2/S4_3_3.lean`: the Karatsuba identity on integers, recursive Karatsuba multiplication on naturals proved equal to multiplication, its cost recurrence `T(k + 1) = 3 T(k) + 8 * 2 ^ k` with the closed form `T(k) + 8 * 2 ^ k = 9 * 3 ^ k` and the bound `O(n ^ (log 3 / log 2))`, the Toom-Cook interpolation identity for three points, the inequality behind Algorithm T, the pairwise coprime moduli of the modular method, an abstract form of its `O(n ^ (log_3 6))` bound, and the transform with a power of the root.
- Statements and solutions of exercises 4.3.3-1, 2, 3, 6 and 9 in `TAOCP/Problems/S4_3_3/` and `TAOCP/Solutions/S4_3_3/`.
- Section 6.4 (hashing) in `TAOCP/V3/S6_4.lean`: open addressing as a pure model with linear probing and double hashing, proved to find exactly the inserted keys and to keep every key reachable; the uniform probing means `(M + 1) / (M + 1 - N)` and `((M + 1) / N) (H_{M+1} - H_{M-N+1})` as exact identities over `ℚ`; and the count `(1 - N / M) M^N` of linear probing hash sequences that leave a cell empty. Statements of exercises 6.4-20, 24 and 29 in `TAOCP/Problems/S6_4/`, and the solution of 6.4-20 in `TAOCP/Solutions/S6_4/`.
- Section 6.3 (digital searching) in `TAOCP/V3/S6_3.lean`: tries over digit lists (Algorithm T) and binary digital search trees (Algorithm D) with insertion and search proved correct for prefix-free key sets, a search inspects at most `k.length + 1` nodes of a digital search tree, the depth of a trie and the height of a digital search tree are bounded by the key length, and the variant without the shifted copy of the argument.
- Statements of exercises 6.3-6, 7 and 8 in `TAOCP/Problems/S6_3/`, and solutions of exercises 6 and 8 in `TAOCP/Solutions/S6_3/`. Exercise 7 is stated only.
- Section 5.2.5 (sorting by distribution) in `TAOCP/V3/S5_2_5.lean`: Algorithm R with the queues as lists, proved to sort every list of keys below `M ^ p` in `p` stable passes and to return a permutation of the input (key lemma: a stable distribution on digit `k` of a list sorted on the lower digits gives a list sorted on the digits up to `k`), the exact cost `p` passes of `N` records each, Table 1 of the book, the stack variant with alternating hooking order, and the radix sort of two's and ones' complement keys.
- Statements and solutions of exercises 5.2.5-2, 4, 8 and 11 in `TAOCP/Problems/S5_2_5/` and `TAOCP/Solutions/S5_2_5/`.
- Section 5.4.1 (multiway merging and replacement selection) in `TAOCP/V3/S5_4_1.lean`: `P`-way merging through a balanced selection tree, proved to return an increasing permutation of the concatenated runs with at most `⌈lg P⌉` matches per output record, and replacement selection with memory for `P` records, proved to give increasing runs whose concatenation is a permutation of the input, with every run but the last at least `P` long.
- Statements and solutions of exercises 5.4.1-1, 3, 7 and 15 in `TAOCP/Problems/S5_4_1/` and `TAOCP/Solutions/S5_4_1/`.
- Section 5.3.2 (minimum-comparison merging) in `TAOCP/V3/S5_3_2.lean`: a decision-tree model of merging with `M m n` the least height, the bound `⌈lg C(m + n, m)⌉ ≤ M m n`, straight merging with `M m n + 1 ≤ m + n`, Theorem M (`M m m + 1 = 2 m` and `M m (m + 1) = 2 m`), `M 1 n = ⌈lg (n + 1)⌉`, relation (12), and the Hwang-Lin count (19) with relation (18) and the bound `H m n + 1 ≤ m + n`.
- Statements of exercises 5.3.2-2, 8, 9, 15 and 20 in `TAOCP/Problems/S5_3_2/`, and their solutions in `TAOCP/Solutions/S5_3_2/`.
- Section 3.4.2 (random sampling and shuffling) in `TAOCP/V2/S3_4_2.lean`: Algorithm P as a map from choice sequences to permutations with the bijection of the `n!` sequences onto the `n!` permutations, Algorithm S as a function of uniform numbers and as a weighted count of decision sequences with probability `1 / C(N, n)` for every `n`-subset, the mean `(N + 1) n / (n + 1)` of the records inspected, and the uniformity of Algorithm R and of Floyd's method as counts of choice sequences.
- Statements of exercises 3.4.2-2, 5, 7, 9 and 17 in `TAOCP/Problems/S3_4_2/`, and their solutions in `TAOCP/Solutions/S3_4_2/`.
- Section 4.4 (radix conversion) in `TAOCP/V2/S4_4.lean`: Methods 1a, 1b, 2a and 2b as functions on digit lists and exact rationals, each proved correct with the right digit count, the round trip of single-precision fractions (`b ^ m ≤ B ^ M` suffices and is sharp), the procedure of exercise 3 with the fewest places, and mixed-radix Methods 1a and 1b.
- Statements and solutions of exercises 4.4-3, 4 and 7 in `TAOCP/Problems/S4_4/` and `TAOCP/Solutions/S4_4/`.
- Section 6.2.2 (binary tree searching) in `TAOCP/V3/S6_2_2.lean`: binary search trees as an inductive type, Algorithm T as a pure insert with the invariant and search correctness proved, `E = I + 2n`, the random-order recurrence and the closed form `C_n = 2(1 + 1/n) H_n - 3` for a successful search, and Algorithm D with step D1.5. Statements and solutions of exercises 6.2.2-1, 14 and 15, and the statements of exercises 7 and 16, in `TAOCP/Problems/S6_2_2/` and `TAOCP/Solutions/S6_2_2/`.
- Section 6.2.3 (balanced trees) in `TAOCP/V3/S6_2_3.lean`: binary trees with height, size and in-order list, balanced (AVL) trees, and Theorem A: at least `F (h + 2) - 1` nodes for height `h`, attained by the Fibonacci tree, with the bound `h < log_φ (n + 2) + log_φ √5 - 2` over `ℝ`. Algorithm A as a pure function with single and double rotations, proved to keep the tree balanced, sorted in symmetric order and its key set exact, with the height growing by at most one.
- Statements of exercises 6.2.3-3, 4, 5, 10 and 24 in `TAOCP/Problems/S6_2_3/`, and solutions of exercises 4 (the Fibonacci tree is not always the deepest) and 24 in `TAOCP/Solutions/S6_2_3/`. Exercises 3, 5 and 10 are stated only.
- Section 4.3.1 (classical algorithms) in `TAOCP/V2/S4_3_1.lean`: radix-`b` digit lists with a value function, Algorithms A, S and M and short division proved correct, mixed-radix and column addition, digit comparison, and Theorem B (`q̂ - 2 ≤ q ≤ q̂`) over `ℤ`. Statements and solutions of exercises 4.3.1-2, 4, 9, 11, 12, 14, 16 to 21, 23 and 43 in `TAOCP/Problems/S4_3_1/` and `TAOCP/Solutions/S4_3_1/`.
- Section 5.2.3 (sorting by selection) in `TAOCP/V3/S5_2_3.lean`: straight selection on a list, proved to return an increasing permutation of the input with exactly `n (n - 1) / 2` comparisons, and not stable. Heapsort on an array `ℕ → β`: the heap property, the siftdown loop with its invariant, heap creation, and the selection phase, proved to sort and to rearrange the array, with at most `3 n (⌊lg n⌋ + 1)` comparisons. Insertion into a heap, proved to keep the heap property in at most `⌊lg (n + 1)⌋` moves.
- Statements of exercises 5.2.3-1, 16, 17 and 22 in `TAOCP/Problems/S5_2_3/`, and their solutions in `TAOCP/Solutions/S5_2_3/`.
- Section 4.5.3 (analysis of Euclid's algorithm) in `TAOCP/V2/S4_5_3.lean`: the division step count `divSteps`, Lamé's theorem with the Fibonacci pairs as the worst case (Theorem F), the bound of Corollary L in terms of `log_φ`, the continuants `cont` with the matrix product, the reversal symmetry, the determinant identity (8), Euler's splitting and the Morse code sum.
- Statements of exercises 4.5.3-2, 3, 4, 28, 32 and 39 in `TAOCP/Problems/S4_5_3/`, and solutions of exercises 2, 4, 28, 32 and 39 in `TAOCP/Solutions/S4_5_3/`. Exercise 3 is stated only.
- Section 6.2.1 (searching an ordered table) in `TAOCP/V3/S6_2_1.lean`: binary search on a sorted table proved correct (it finds the key exactly when present), at most `⌊lg N⌋ + 1` comparisons, a `Fin`-indexed wrapper, binary trees with internal and external path lengths (`epl = ipl + 2N`), the total cost of the successful searches as the path length plus `N`, the level generating functions, the variance relation, increments of the uniform search, the model `1 + p C(pN) + q C(qN)`, and the Thue trees.
- Statements and solutions of exercises 6.2.1-1, 3, 8(a), 20(a), 25 and 28 in `TAOCP/Problems/S6_2_1/` and `TAOCP/Solutions/S6_2_1/`.

## v0.0.14 - 2026-12-02

### Added

- Section 5.2.4 (sorting by merging) in `TAOCP/V3/S5_2_4.lean`: the stable two-way merge of sorted lists, proved sorted, a permutation of the concatenation and stable, with its comparison count between `min m n` and `m + n - 1` and both bounds reached. Top-down merge sort with the worst-case bound `n ⌈lg n⌉ - 2^⌈lg n⌉ + 1`, bottom-up merge sort with `⌈lg n⌉` passes, both proved sorted, a permutation of the input and stable, inversion counting by merge sort, and the update merge. Definitions of the list merge sort of exercise 14 and of the online merge sort of exercise 17.
- Statements of exercises 5.2.4-2, 3, 7, 11, 14, 17 and 21 in `TAOCP/Problems/S5_2_4/`, and solutions of exercises 3, 7, 11 and 21 in `TAOCP/Solutions/S5_2_4/`. Exercises 2, 14 and 17 are stated only.
- Section 4.6.3 (evaluation of powers) in `TAOCP/V2/S4_6_3.lean`: the right-to-left binary method on a monoid, proved to compute `x ^ n` with exactly `λ n + ν n - 1` multiplications, addition chains with their shortest length `ell`, the bounds `⌈lg n⌉ ≤ ell n ≤ λ n + ν n - 1`, `ell (2 ^ A) = A`, and a table of `ell n` for `n ≤ 32` by exhaustive search. Statements of exercises 4.6.3-1, 16 and 30 in `TAOCP/Problems/S4_6_3/`, and their solutions in `TAOCP/Solutions/S4_6_3/`.
- Section 6.1 (sequential searching) in `TAOCP/V3/S6_1.lean`: sequential search on a list with its first-match property, the cost `i + 1` of a successful search and the mean `(N + 1) / 2`, the expected cost `∑ (i + 1) p i` and the rearrangement theorem (decreasing probabilities minimize it), the worst arrangement by reversal, the variance `(N² - 1) / 12`, the binary distribution mean, and the ordering of tests by `T / (1 - p)`.
- Statements of exercises 6.1-1, 7, 10, 14 and 16 in `TAOCP/Problems/S6_1/`, and their solutions in `TAOCP/Solutions/S6_1/`.
- Section 4.5.1 (fractions) in `TAOCP/V2/S4_5_1.lean`: reduction to lowest terms, and the gcd-based product and sum formulas, each proved equal to the operation of `ℚ`. Statements of exercises 4.5.1-1, 2 and 5 in `TAOCP/Problems/S4_5_1/`, and their solutions in `TAOCP/Solutions/S4_5_1/`.
- Section 3.2.1.2 (choice of multiplier) in `TAOCP/V2/S3_2_1_2.lean`: the linear congruential sequence, its period, the three conditions of Theorem A, and the proof that they give the full period `m` (through the valuation of `1 + a + ⋯ + a^(n-1)`). The converse is stated as `theoremA`. Statements of exercises 3.2.1.2-1 to 4 in `TAOCP/Problems/S3_2_1_2/`, and solutions of exercises 1, 2 and 4 in `TAOCP/Solutions/S3_2_1_2/`. Exercise 3 is stated only.
- Section 5.2.1 (sorting by insertion) in `TAOCP/V3/S5_2_1.lean`: straight insertion on a list with a key, proved to return an increasing permutation of the input and to be stable, the number of moves proved equal to the number of inversions of the list and, for a permutation of `Fin n`, to `inv` of Section 5.1.1, with the mean `n (n - 1) / 4` and the bound `n (n - 1) / 2`.
- Statements of exercises 5.2.1-1, 2, 7 and 21 in `TAOCP/Problems/S5_2_1/`, and solutions of exercises 1, 2 and 21 in `TAOCP/Solutions/S5_2_1/`. Exercise 7 is stated only.
- Section 5.2.2 (sorting by exchanging) in `TAOCP/V3/S5_2_2.lean`: the bubble sort on lists with a key, proved to return a sorted rearrangement, to make as many exchanges in all as the input has inversions, and to be stable; quicksort on lists, proved to return a sorted rearrangement; and the closed form `2 (n + 1) H_n - 4 n` of the mean number of comparisons of quicksort, as the unique solution of its recurrence.
- Statements of exercises 5.2.2-1, 2, 3 and 6 in `TAOCP/Problems/S5_2_2/`, and a solution of exercise 3 in `TAOCP/Solutions/S5_2_2/`.
- Section 5.3.1 (minimum-comparison sorting) in `TAOCP/V3/S5_3_1.lean`: comparison trees, the bound `⌈lg n!⌉` on the height of a tree that sorts `n` records and the bound on the total number of comparisons over all inputs, the closed form of binary insertion `B(n) = n⌈lg n⌉ - 2^⌈lg n⌉ + 1`, the count `F(n)` of merge insertion as `∑ ⌈lg (3k/4)⌉`, and the minimal external path length of binary trees.
- Statements of exercises 5.3.1-13, 14, 20, 21 and 25 in `TAOCP/Problems/S5_3_1/`, and their solutions in `TAOCP/Solutions/S5_3_1/`.
- Section 5.3.3 (minimum-comparison selection) in `TAOCP/V3/S5_3_3.lean`: selection by comparison trees, the symmetry `V_r(n) = V_(n+1-r)(n)`, `V_1(n) = n - 1` by an adversary argument, knockout tournaments, the tournament bound for `V_2(n)`, and the Hadian-Sobel bound `V_t(n) ≤ n - t + (t - 1) ⌈lg (n + 2 - t)⌉` with a proof of correctness (median of five in six comparisons).
- Statements of exercises 5.3.3-3, 4, 5, 9, 10, 12, 16 and 22 in `TAOCP/Problems/S5_3_3/`, and the solution of exercise 9 in `TAOCP/Solutions/S5_3_3/`.
- Section 5.1.3 (runs) in `TAOCP/V3/S5_1_3.lean`: descents and ascents of a word, the Eulerian numbers as the count of permutations with `k` descents, their symmetry `⟨n, k⟩ = ⟨n, n-1-k⟩`, the total `n!`, the mean `(n+1)/2` of the number of runs, and the statement of the recurrence.
- Statement of exercise 5.1.3-17 in `TAOCP/Problems/S5_1_3/`.
- Section 5.1.2 (permutations of a multiset) in `TAOCP/V3/S5_1_2.lean`: words with a given content, their inversions, the `q`-multinomial generating function `[n]! / ([n₁]! [n₂]! ...)` of the inversions, and the count of the words as the multinomial coefficient.
- Statements of exercises 5.1.2-1, 6, 16, 17, 18 and 23 in `TAOCP/Problems/S5_1_2/`, and solutions of exercises 1 and 16 in `TAOCP/Solutions/S5_1_2/`.
- Section 4.5.2 in `TAOCP/V2/S4_5_2.lean`: Euclid's algorithm with its step count and Lamé's bound through Fibonacci numbers, the binary gcd on `ℕ` with a bit-length bound on its steps, and the extended Euclid loop with its cofactor invariants, each proved equal to `Nat.gcd`, `Nat.gcdA` and `Nat.gcdB`. Statements of exercises 4.5.2-2 to 4, 9, 10, 11, 15 to 17, 41 and 42 in `TAOCP/Problems/S4_5_2/`, and solutions of exercises 2, 4, 9, 15, 16, 17, 41 and 42 in `TAOCP/Solutions/S4_5_2/`. Exercises 3, 10 and 11 are stated only.
- Section 5.1.4 (tableaux and involutions) in `TAOCP/V3/S5_1_4.lean`: standard Young tableaux of a `YoungDiagram`, hook lengths, row insertion and the Robinson-Schensted pair `rs`, the counts of the tableaux of the one-row, one-column and `(2, 1)` shapes, and the hook length formula, the sum of squares, the involution count, the two-row Catalan count, Schensted's theorem and the Robinson-Schensted bijection as stated propositions.
- Statements of exercises 5.1.4-1, 5, 6, 7, 8, 29, 33 and 34 in `TAOCP/Problems/S5_1_4/`, and solutions of exercises 1 and 8 in `TAOCP/Solutions/S5_1_4/`.

## v0.0.13 - 2026-12-02

### Added

- Solutions of exercises 5.1.1-11, 13, 14, 15 and 29 in `TAOCP/Solutions/S5_1_1/`. Exercise 11 has both parts, the transitivity of the inversion sets and the rebuilding of a permutation from a transitive set with a transitive complement. Exercise 13 counts the permutations with a given number of inversions modulo `m`. Exercise 14 is the pentagonal number theorem in Franklin form and exercise 15 the generating function of the partitions into at most `n` parts, both from the partition series of Mathlib. Exercise 29 shows `inv (π π') + 2 c = inv π + inv π'` for the number `c` of common inversions. Exercise 28 is still only stated.
- Section 5.1.1 (inversions) in `TAOCP/V3/S5_1_1.lean`: the inversion table of a permutation of `Fin n`, its bounds, the bijection between permutations and tables, the generating function `∏ (1 + z + ... + z^k)`, and the mean `n (n - 1) / 4` of the number of inversions.
- Statements of exercises 5.1.1-1, 3, 7 to 9, 11, 13 to 15, 28 and 29 in `TAOCP/Problems/S5_1_1/`, and solutions of exercises 1, 3, 7, 8 and 9 in `TAOCP/Solutions/S5_1_1/`.

## v0.0.12 - 2026-12-02

## v0.0.11 - 2026-12-01

## v0.0.10 - 2026-12-01

## v0.0.9 - 2026-12-01

## v0.0.8 - 2026-12-01

### Fixed

- Statement of exercise 1.2.4-6: part (b) is `⌈√⌈x⌉⌉ = ⌈√x⌉`, part (c) is `⌈√⌊x⌋⌉ = ⌈√x⌉`, `x` is any real with `x ≥ 0`, and the answer is (true, true, false). The solution follows the new statement. The docstring of exercise 1.2.5-20 has the bound `t^2 e^(-t) / m`.

## v0.0.7 - 2026-12-01

### Fixed

- Statements of exercises 1.2.6-39, 47, 49 and 56. Exercise 39 asks only for the plain row sum and the sum with signs `(-1) ^ k`. Exercise 47 has the simpler formula `C(-1/2, k) = (-1/4) ^ k C(2k, k)` as its answer. Exercise 49 is the identity of the exercise, a sum of products of `C(r, k)` and `C(-r, m - 2k)`, in place of a different identity. Exercise 56 no longer claims that each triple is unique, which the exercise does not ask. The docstring of exercise 68 explains why the ceiling of `n p` is used. The solutions of exercises 39, 47 and 56 follow the new statements.

### Added

- Solutions of exercises 1.2.6-40 to 44, 53, 58, 61 and 68 in `TAOCP/Solutions/S1_2_6/`. Exercise 40 links the beta integral to the Gamma function, and exercises 41 to 44 follow from it. Exercise 53 has both parts, exercise 58 is the q-binomial theorem, exercise 61 is the inverse relation of the Stirling numbers, and exercise 68 is the mean absolute deviation with `m = ⌈n p⌉`.
- Statements of exercises 1.2.10-1, 3 to 11, 13 to 15 and 18 to 22 in `TAOCP/Problems/S1_2_10/`, and solutions of exercises 1, 4, 5, 8 and 19 in `TAOCP/Solutions/S1_2_10/`. The new definition `kappa` in `TAOCP/V1/S1_2_10.lean` is the semi-invariant of Eq. (23). Exercises 2, 12, 16 and 17 are not stated, because they ask for general distributions.
- Statement of exercise 1.2.6-65, Eqs. (59) and (60) for complex `r` and `z` with `Re z > 0`.

## v0.0.6 - 2026-12-01

### Fixed

- Statements of exercises 1.2.9-10, 15, 17, 22 and 25. Exercise 10 asks for the sum over partitions of `e_m` in place of a recurrence, exercise 15 also covers `z = -1/4`, exercises 17 and 22 take a general exponent in place of a natural number, and exercise 25 has the right sum, with the value `C(n, n/2)` for even `n` and 0 for odd `n`. The new aggregator `TAOCP/Problems/S1_2_9.lean` imports the problems of Section 1.2.9.
- Statements of exercises 1.2.5-10 and 1.2.5-22. Exercise 10 now says that `Γ(x + 1) = x Γ(x)` holds wherever `Γ(x)` is finite. The old statement said that the identity fails for some real `x`, and it held only because Mathlib sets `Γ(0) = 0`. Exercise 22 gets part (c), which says that the hypothesis forces `x!` to be the limit of Eq. (13). The solution of exercise 10 is proved again.
- Statement of exercise 1.2.7-20: the series may converge only conditionally and the integral is improper at 1, as in the book. The old statement assumed absolute convergence with the weights `H_k`. The new one assumes that the sum on the left converges, since it can diverge when `f(x₀)` converges.
- The missing aggregator `TAOCP/Problems/S1_2_6.lean`, which `TAOCP/Problems.lean` imports. Main did not build without it.
- Statements of exercises 1.2.6-21 to 1.2.6-24, 1.2.6-27 and 1.2.6-30: exercise 21 now says that the identity fails as a polynomial identity for every `r`, `m`, `n`, exercise 22 has the right special value of `s`, Eq. (26) holds without the condition `r ≠ t k`, and exercise 30 has the closed form for all `n` and `m`.

### Added

- Statements of exercises 1.2.6-59 to 1.2.6-64 and 1.2.6-66 to 1.2.6-68 and solutions of exercises 59, 60 and 67 in `TAOCP/Problems/S1_2_6/` and `TAOCP/Solutions/S1_2_6/`. Exercises 61 to 64, 66 and 68 are stated and not yet proved. Exercise 65 is not stated.
- Statements of exercises 1.2.6-51 to 1.2.6-58 and solutions of exercises 52, 54, 55 and 56 in `TAOCP/Problems/S1_2_6/` and `TAOCP/Solutions/S1_2_6/`. Exercises 51, 53, 57 and 58 are stated and not yet proved.
- Statements of exercises 1.2.6-43 to 1.2.6-50 and solutions of exercises 47, 48 and 50 in `TAOCP/Problems/S1_2_6/` and `TAOCP/Solutions/S1_2_6/`. Exercises 43 to 46 and 49 are stated and not yet proved.
- Statements of exercises 1.2.6-35 to 1.2.6-42 and solutions of exercises 35, 36, 37 and 39 in `TAOCP/Problems/S1_2_6/` and `TAOCP/Solutions/S1_2_6/`, with the helper file `TAOCP/Solutions/S1_2_6/Helpers.lean`. Exercises 38, 40, 41 and 42 are stated and not yet proved.
- Solution of exercise 1.2.9-18: the sums of products over strictly and weakly increasing sequences are Stirling numbers, by recurrences on `n`.
- Statement of exercise 1.2.9-23 (Carlitz's sums) and the solutions of exercises 1.2.9-7, 15 and 25, with the helper file `TAOCP/Solutions/S1_2_9/Basic.lean` for sequences given by sums over partitions. The solutions of exercises 10 and 17 follow their new statements.
- Solutions of exercises 1.2.5-16, 1.2.5-22, 1.2.7-3, 1.2.7-5, 1.2.7-9 and 1.2.7-13. Exercise 1.2.7-5 bounds `H_10000` by two sums of integers that the kernel computes.
- Solution of exercise 1.2.6-34 in `TAOCP/Solutions/S1_2_6/`: Abel's formula for rising powers, from Eq. (26).
- Solutions of exercises 1.2.7-14, 15, 16, 19, 23 and 25 in `TAOCP/Solutions/S1_2_7/`.
- Solutions of exercises 1.2.7-1, 2, 4, 6, 10 and 11 in `TAOCP/Solutions/S1_2_7/`.
- Solutions of exercises 1.2.5-10 to 1.2.5-25 (the ones that are proved) in `TAOCP/Solutions/S1_2_5/`.
- Solutions of exercises 1.2.5-1 to 1.2.5-9 in `TAOCP/Solutions/S1_2_5/`.
- Solution of exercise 1.2.6-31 in `TAOCP/Solutions/S1_2_6/`, by three Vandermonde convolutions.
- Statements of the exercises 18, 19, 20, 22, 24 and 25 of Section 1.2.9 in `TAOCP/Problems/S1_2_9/`, and the solutions of 20 and 24 in `TAOCP/Solutions/S1_2_9/`.
- Solutions of exercises 1.2.6-22, 1.2.6-24, 1.2.6-27, 1.2.6-28 and 1.2.6-30 in `TAOCP/Solutions/S1_2_6/`. Exercise 24 proves Eq. (26) in full, as a polynomial identity in `s`.
- Statements of the exercises 10 to 17 of Section 1.2.9 in `TAOCP/Problems/S1_2_9/`, and the solutions of 10, 12, 14, 16 and 17 in `TAOCP/Solutions/S1_2_9/`.
- `TAOCP/V1/S1_3_2.lean`: Program M of Section 1.3.2, the book's ten instructions, proved correct as a subroutine with its exact time `5 + 5 n + 3 A` from the call to the return (`programM_correct`, `programM_time`, `programM_call`), for every byte size. `A` is linked to the count of Section 1.2.10 (`changes_eq_chg`), which gives the mean time `5 n + 2 + 3 H_n` over the orders of `n` distinct values (`programM_mean_time`). The MIXAL text assembles to the same words for the byte sizes 64 and 100.
- Solutions of exercises 1.2.6-23, 1.2.6-29, 1.2.6-32 and 1.2.6-33 in `TAOCP/Solutions/S1_2_6/`.
- Solutions of exercises 1.2.6-16 to 1.2.6-21 in `TAOCP/Solutions/S1_2_6/`, with the helper file `Basic.lean` for sums over the integers.
- Solutions of exercises 1.2.6-10 to 1.2.6-15 (Lucas congruences, Kummer's theorem, sums of powers, Eq. (13)) in `TAOCP/Solutions/S1_2_6/`.
- Solutions of exercises 1.2.6-1 to 1.2.6-9 in `TAOCP/Solutions/S1_2_6/`.
- Statements of exercises 1.2.6-26 to 1.2.6-34 (binomial coefficients) in `TAOCP/Problems/S1_2_6/`.
- Statements of exercises 1.2.6-18 to 1.2.6-25 (binomial coefficients) in `TAOCP/Problems/S1_2_6/`.
- Statements of exercises 1.2.6-10 to 1.2.6-17 (binomial coefficients) in `TAOCP/Problems/S1_2_6/`.
- Statements of exercises 1.2.6-1 to 1.2.6-9 (binomial coefficients) in `TAOCP/Problems/S1_2_6/`.
- Statements of the exercises 1, 2, 3, 5, 6, 7, 8 and 9 of Section 1.2.9 (generating functions) in `TAOCP/Problems/S1_2_9/`, and the solutions of 1, 2, 3, 5, 6, 8 and 9 in `TAOCP/Solutions/S1_2_9/`.
- `TAOCP/MIX/Logic`: STJ with the field `(0:2)` as a record update (`State.exec_stj_addr`, from `Word.store_zero_two`), and the rule `Triple.code_pre` for code that the precondition puts in memory, such as the return jump that a subroutine stores before it runs.

## v0.0.5 - 2026-12-01

### Added

- Statements of the 25 exercises of Section 1.2.7 (harmonic numbers) in `TAOCP/Problems/S1_2_7/`, with the fidelity checks in `TAOCP/Fidelity/S1_2_7.lean` and the records in `fidelity/S1_2.yaml`.
- Statements of the 25 exercises of Section 1.2.5 (factorials) in `TAOCP/Problems/S1_2_5/`, with the fidelity checks in `TAOCP/Fidelity/S1_2_5.lean` and the records in `fidelity/S1_2.yaml`.
- `TAOCP/MIX/Assembler/Syntax.lean`: the `mixal NAME where` block, which parses MIXAL lines (`LABEL OP A,I(F)`, expressions, W-values, literal `=...=`, `ALF "..."`, local symbols as `«2H»`, `«2B»`, `«2F»`, and `*`) into a `Source`, runs the passes for byte size 64 and reports errors at the line. Checks in `SyntaxTests.lean` with own programs: sum of an array, maximum search, literals, local symbols, fields, and errors.
- `TAOCP/MIX/Logic/Example.lean`: a worked example of the MIX program logic, a program of our own that finds the largest of `n` words and its last place. `maxSpec` proves it correct with the exact time `6 n + 3 A` from entry to the HLT, where `A` is the number of changes of the maximum, and `maxHalts` gives the halted state after `6 n + 3 A + 1` units, for every byte size.
- `TAOCP/MIX/Logic/Simulation.lean`: the cost of a run of a computational method as a sum of step times, its form as a sum of step counts (`cost_eq_sum_visits`, `cost_steps_eq_sum_count`), and the simulation lemma: if each block of MIX code does some steps of the method with their time, the code goes from an input to the output with the cost of the whole computation.
- `TAOCP/MIX/Logic/Hoare.lean` and `Common.lean`: Hoare triples with exact time for MIX code, `Triple c W P e t x Q`, with the rules for sequencing, one instruction, jumps, conditional jumps, a loop with an invariant and a variant (the times of the iterations are summed), consequence, cases, existentials and a frame rule, each proved sound with respect to `State.run`; the proof system `Derives` with `Derives.sound`; `Triple.halts` for an exit at HLT; short forms for ENTi, INCi, DECi, LDA and CMPA.
- `TAOCP/MIX/Logic/Step.lean` and `Frame.lean`: the first part of the MIX program logic. One lemma for the step of each class of instructions, and frame lemmas: the time of a step is the time of its instruction, only a store or MOVE writes memory, only a jump changes the program counter, and only HLT changes the status.
- Solution of exercise 1.2.3-38 (Cauchy's determinant) in `TAOCP/Solutions/S1_2_3/Ex38.lean`, by induction on the size with one row operation and one column operation per step.
- `TAOCP/MIX/Assembler/Pass.lean`: the two passes of the MIXAL assembler as functions on a list of lines (`assemble`): location counter, `EQU`, `ORIG`, `CON`, `ALF`, `END`, future references, local symbols, literal constants after the program, and errors with the line index. Checks in `PassTests.lean` for the byte sizes 64 and 100, including a run of an assembled program.
- `TAOCP/MIX/Assembler/Expr.lean`: the data of a MIXAL line, expressions evaluated from left to right (`+ - * / // :`), and the symbol table with local symbols `nH`, `nB`, `nF`, with checks by `decide`.
- Solutions of exercises 1.2.3-27, 1.2.3-31, 1.2.3-33, 1.2.3-34, 1.2.3-36, 1.2.3-37, 1.2.3-39 and 1.2.3-42 in `TAOCP/Solutions/S1_2_3`.
- Solutions of exercises 1.2.3-1, 1.2.3-6, 1.2.3-7, 1.2.3-8, 1.2.3-11, 1.2.3-12, 1.2.3-13, 1.2.3-14, 1.2.3-19 and 1.2.3-25 in `TAOCP/Solutions/S1_2_3`.
- `TAOCP/MIX/Examples.lean`: checks of single instructions by `decide`: MOVE (with overlap and with `F = 0`), CMPA and CMP1 on fields and on minus zero, the jumps taken and not taken with rJ (JMP, JSJ, JL, JNE, JLE, JOV, JNOV, JAZ, JAP, JANN, J1P, J1N), STJ, ENTA and ENN with `M = 0`, ADD with a zero sum, LDAN of a field without the sign, LD1 of a word that does not fit, and instruction encode and decode round trips.

### Fixed

- `TAOCP/V1/S1_2_11.lean`: Eq. (10) of Section 1.2.11.1 was stated in the reverse direction; it now says that a quantity `O(f(n) g(n))` is `f(n)` times a quantity `O(g(n))`, and the old statement is kept as `eq10_rev`. Eqs. (12) and (13) are now stated for complex `z` (the real forms are `eq12_real` and `eq13_real`). Added Eqs. (11) and (14) of Section 1.2.11.1, Eq. (4) and the leading term of Stirling's formula (19) of Section 1.2.11.2, and `B_m(1) = B_m` in `bernoulli_poly_zero_one`; the module docstring lists the items left out.
- `TAOCP/V1/S1_2_10.lean`: the model of Algorithm M is checked against the book. Added the general Eqs. (2) and (3) for a generating function, Eqs. (2) and (3) for the count of Algorithm M (mean `H_n - 1`, variance `H_n - H_n^(2)`), the product form (8), Eqs. (17) and (20), and the tail bounds (24) and (25); the docstrings now say which statements are partial.
- `TAOCP/V1/S1_2_9.lean`: the sum `hh` is Eq. (35), not Eq. (33); Eq. (33) is now stated as a sum over exponent vectors. Added operation D, Eq. (19) for a real exponent and Eq. (25), and the module docstring now lists the partial forms and the items left out.
- `TAOCP/MIX`: the docstrings now say plainly which results the model chooses where the book leaves them undefined (DIV overflow, NUM overflow), that the floating point operations stop with `Fault.field`, and why HLT takes 1u.
- `TAOCP/V1/S1_2_1.lean`: the assertion of Algorithm E now names the assertions A1 to A6 of Fig. 4. Added Eqs. (1) and (4), the method of inductive assertions, and the proof that Algorithm E is an algorithm that is valid for every input state. Docstrings now give each item its book number.
- `TAOCP/V1/S1_2_2.lean`: added Eqs. (2) and (3), the integer form of Eq. (5), the uniqueness of roots with Eq. (6) as a definition, Eq. (7) with the decimal bounds, the powers with base below 1, and Eq. (19) in the book's form. The digit count lemmas no longer claim to be items of the section.
- `TAOCP/V1/S1_2_3.lean`: Eqs. (13) to (15) now cite Examples 2 to 4, not 1 to 3, and the module names the four rules (a) to (d). Added Example 1, Eqs. (16), (18) and (20), Eq. (5) with the book's condition on `p`, Eq. (17) over all integers, and rules (b), (c) and (d) for products. Removed a stray `DecidableEq ℤ` argument of `eq11`.

## v0.0.4 - 2026-12-01

### Added

- `TAOCP/MIX/Instr.lean`, `Timing.lean`, `Ops.lean`, `Semantics.lean`, `Examples.lean`: the instruction format, the times of the table of Section 1.3.1, word level arithmetic, and a one-step function for all instructions except input and output, with example programs.
- Solutions of exercises 1.2.3-17, 1.2.3-20, 1.2.3-24, 1.2.3-28, 1.2.3-30 and 1.2.3-32 in `TAOCP/Solutions/S1_2_3`.
- `TAOCP/MIX/Machine.lean`: the state of the MIX machine (registers, toggle, indicator, 4000 words, program counter, clock, status), the faults for undefined cases, and programs as a memory image with a start address.
- `TAOCP/MIX/Word.lean` and `TAOCP/MIX/Field.lean`: MIX words for any byte size from 64 to 100, field specifications, and the load and store of a field with their basic lemmas.
- Solutions of exercises 1.2.3-2, 1.2.3-4, 1.2.3-5, 1.2.3-15 and 1.2.3-16 in `TAOCP/Solutions/S1_2_3`.
- Solutions of exercises 1.2.2-19 to 1.2.2-23, 1.2.2-29 and 1.2.2-30 in `TAOCP/Solutions/S1_2_2`.
- Solutions of exercises 1.2.2-11 to 1.2.2-18 in `TAOCP/Solutions/S1_2_2`.
- `TAOCP/V1/S1_2_11.lean`: the O-notation facts (1) to (10), (12), (13), (18) to (21) of Section 1.2.11.1, Euler's summation formula (2) and (3) with the Bernoulli number facts (5) to (9) of Section 1.2.11.2, and the sums `P`, `Q`, `R` with the identity (4) of Section 1.2.11.3.
- `TAOCP/V1/S1_2_10.lean`: the analysis of Algorithm M in Section 1.2.10: the count of permutations by the number of changes of the maximum, the probabilities (4), (5) and (9), the generating function (7), mean and variance (12), (13), (14), (16), Theorem A, and the coin and uniform examples (18), (19), (22).
- `TAOCP/V1/S1_2_9.lean`: the operations on generating functions of Section 1.2.9 (Eqs. (2) to (8), (11) to (20)), the series (22) to (24), (26) to (29) with Stirling numbers and Bernoulli numbers, and the complete homogeneous sums with the recurrence (39).
- Solutions of exercises 1.2.1-15 and 1.2.2-1 to 1.2.2-10 in `TAOCP/Solutions`.
- `TAOCP/V1/S1_2_3.lean`: the numbered equations of Section 1.2.3: the rules for sums, change of variable, interchange of order, domain manipulation, and the arithmetic and geometric progressions.
- `TAOCP/V1/S1_2_2.lean`: the numbered equations of Section 1.2.2: integer powers, the laws of exponents, logarithms, change of base, the digit expansion and the digit count bound.
- `TAOCP/V1/S1_2_6.lean`: the general binomial coefficient equations of Section 1.2.6: the product form (3), the cases of (4), the factorial form (5), symmetry (6), the absorption rules (7) and (8), the addition formula (9), the sums (10), (11), (12) and (18), the binomial theorem (13) to (15), negated upper index (17) and (19), (20), and Vandermonde convolution (21).
- `TAOCP/V1/S1_2_7.lean`: the numbered equations of Section 1.2.7 about `harmonic` and `harmonicPow`: the sum form (1), the bound (2), the limit and bounds of (3), (4) and (5), (6) and (7) for the zeta values, the sums (8), (9) and (10), and Theorem A.
- Algorithm E invariant, induction principle and well-ordering in `TAOCP/V1/S1_2_1.lean`.
- Solutions of exercises 1.2.1-1 to 1.2.1-13 in `TAOCP/Solutions/S1_2_1`.
- Solutions of exercises 1.2.4-1 to 1.2.4-9 in `TAOCP/Solutions/S1_2_4`.
- Solutions of exercises 1.2.4-10 to 1.2.4-19 in `TAOCP/Solutions/S1_2_4`.
- Solutions of exercises 1.2.4-20 to 1.2.4-23 and 1.2.4-25 to 1.2.4-30 in `TAOCP/Solutions/S1_2_4`.
- Solutions of exercises 1.2.4-31 to 1.2.4-34 in `TAOCP/Solutions/S1_2_4`.
- `TAOCP/V1/S1_2_4.lean`: the statements of Section 1.2.4 with their proofs, imported by `TAOCP.lean`.
- `TAOCP/V1/S1_2_5.lean`: the statements of Section 1.2.5 with their proofs, imported by `TAOCP.lean`.

### Fixed

- `TAOCP/V1/S1_2_7.lean`: an audit against the book. Eq. (7) now gives all four zeta values of the book, `ζ(6)` and `ζ(8)` included, with `B_6` and `B_8` proved. `S_succ` and `S_eq_Icc` have docstrings, and the docstrings of Eqs. (3) to (5) now say that (3) is only a weak form and that (4) and (5) cover natural `r ≥ 2`.
- `TAOCP/V1/S1_2_6.lean`: an audit against the book. `binom_nat` has a docstring, Eq. (13) explains its subtraction on `ℕ`, and the docstrings of Eqs. (15) and (18) say what they leave out. Added Eq. (2) with its example, Eq. (15) for real `r` and `|x| < 1`, Eqs. (37), (38), (41) to (46) and (48) to (50).
- `TAOCP/V1/S1_2_5.lean`: an audit against the book. Eq. (13) now holds for every real `x` that is not a negative integer, as in the book, instead of only `x > 0`. Eqs. (1) and (3) are added, and so is the step `eq8_step` of the proof of Eq. (8). The docstrings of Eqs. (8), (15) and (16) now explain the division on `ℕ` and the values Lean gives at the poles, and the docstring of the example after Eq. (8) is reworded.
- `TAOCP/V1/S1_2_4.lean`: an audit against the book. Eq. (6) now names its item and explains why `%` agrees with `mod`, the display before Eq. (4) on `tan` is added as `tan_kmod_pi`, and the docstrings of Law B and the two exercise results are reworded and cite their exercises.
- The docstring of `TAOCP.harmonicPow` now cites Eq. (4) of Section 1.2.7.

## v0.0.3 - 2026-12-01

## v0.0.2 - 2026-12-01

### Added

- `TAOCP/Solutions.lean` and one file for each section from 1.2.1 to 1.2.6, which import the solution files of the section (spec 06.8). `TAOCP.lean` imports them.
- The rest of the notation table of spec 06.1 in `TAOCP/Notation`: `fallingPow` and `risingPow` with their bridges to `Nat.descFactorial` and `Nat.ascFactorial`, the forms with an exponent in `ℤ`, and the Gamma form of the rising power; `lg` with its bridge to `Nat.log 2`; `ogf` and `egf` in `PowerSeries`; `avg` and `prob` over a finite type; `BigOmegaWith` and `ThetaWith` with their bridges to `IsBigO` and `IsTheta`; a note on `finsum` and `Finset.sum`; and a check that the Bernoulli numbers of the book are `bernoulli`.
- The bridge from `kmod` to `Int.fmod` for every integer divisor, and the bridge from `binom` to `Ring.choose`.
- The command `knuth_algorithm` of spec 06.2 in `TAOCP/Algorithm/Syntax.lean`. It writes an algorithm in the step format of the book as a `CompMethod`, with one transition for each step, so a step count is a count of transitions. `CompMethod` has the new count `visits` and the lemma `steps_eq`.
- Algorithm 1.1E is now written with `knuth_algorithm`, with proofs of termination, of correctness (the output is `Nat.gcd m n`), of the number of steps (`3 T - 1`) and of the count of step E1 (`T`, at most `n`).
- The CSLib pilot of spec 05.3 in `pilot/cslib`, a separate Lake package that is not part of the main build. It writes Algorithm 1.1E, Algorithm 5.2.1S and Program 1.3.2M in two forms, with `knuth_algorithm` and with the `TimeM` and `FreeM` models of CSLib, and proves the step counts in each form. The workflow `pilot` builds it.
- The statements of 17 more exercises of Section 1.2.2 in `TAOCP/Problems`: 1.2.2-9 to 1.2.2-23, 29 and 30, with the checks F1, F2 and F7 in `TAOCP/Fidelity/S1_2_2.lean` and the record in `fidelity/S1_2.yaml`. Exercises 1.2.2-24 to 28 are in the record as skipped, with the reason.
- The statements of 21 exercises of Section 1.2.3 in `TAOCP/Problems`: 1.2.3-1, 2, 4 to 8, 11 to 17, 19, 20, 24, 25, 27, 28 and 30, with the checks F1 and F2 in `TAOCP/Fidelity/S1_2_3.lean` and the record in `fidelity/S1_2.yaml`. The exercises of 1.2.3 up to 30 that are not stated are in the record as skipped, with the reason.
- The statements of 9 more exercises of Section 1.2.3 (31 to 34, 36 to 39 and 42) and of the exercises 1.2.4-1 to 11 in `TAOCP/Problems`, with the checks F1 and F2 in `TAOCP/Fidelity/S1_2_3.lean` and the new `TAOCP/Fidelity/S1_2_4.lean`, and the record in `fidelity/S1_2.yaml`. Exercises 1.2.3-35, 40 and 41 are in the record as skipped, with the reason.
- The statements of the exercises 1.2.4-12 to 23 and 25 to 34 in `TAOCP/Problems`, with the checks F1 and F2 in `TAOCP/Fidelity/S1_2_4.lean` and the record in `fidelity/S1_2.yaml`. Exercise 1.2.4-24 is in the record as skipped, with the reason. With this change the project states 100 exercises of Section 1.2.

## v0.0.1 - 2026-11-30

### Added

- The workflow `bump` runs on the first day of each month. It opens a pull request that moves the package to the latest stable Lean release and the Mathlib tag of the same name (spec 09.3).
- The Lake package `TAOCP` on Lean v4.36.0 and Mathlib v4.36.0, with the workflows `build` (the Mathlib cache, the build, the record `lean-record` and the axiom check), `check` (the writing rules, the escape hatches, the hashes of the pinned files and the workflow lint) and `scorecard`.
- The notation of spec 06.1 in `TAOCP/Notation`: `kmod` (the mod of Eq. 1.2.4-1 on a floor ring), `binom` (the binomial coefficient with a top index in a ring and a bottom index in `ℤ`), `iverson`, `stirling1` and `stirling2`, `harmonicPow`, `fibInt`, `eulerian` and `BigOWith`. Each one has its bridge to Mathlib, except `kmod`, which has a bridge to `Int.emod` for a positive divisor only.
- `TAOCP/Algorithm/CompMethod.lean`: the computational method of Section 1.1 as a structure, with `run`, `Terminates`, `IsAlgorithm`, `steps`, `output` and the step count `count`.
- `TAOCP/V1/S1_1.lean`: Algorithm E of Section 1.1 in the step format, with a kernel check of one run.
- `TAOCP/Base/Check.lean`: a `#check` of each Mathlib name of spec 05.1 at the pin.
- The extended Algorithm E of Section 1.2.1 in `TAOCP/V1/S1_2_1.lean`, with Eqs. (6) as a predicate.
- The statements of 20 exercises of Section 1.2 in `TAOCP/Problems`: 1.2.1-1 to 1.2.1-13, 1.2.1-15, and 1.2.2-1, 2, 3, 4, 7 and 8.
- The checks F1, F2 and F7 of these statements in `TAOCP/Fidelity`, and the record of F1 to F4 in `fidelity/S1_2.yaml`.
- `scripts/f4.py`, which fails when an answer repeats a sum, a product or the statement. The `check` workflow runs it.

### Changed

- `manifests/notation.sha256` also pins the algorithm files of `TAOCP/V1` to `TAOCP/V4`.

### Fixed
