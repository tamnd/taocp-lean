/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib

/-!
# The Mathlib names of spec 05.1

Spec 05.1 lists the Mathlib names that the project uses, by section of the book. Some of the names were read at Mathlib v4.35.0. This file checks each name at the pin, Mathlib v4.36.0. When a name moves or is removed in a later Mathlib, the build fails here first, and the bump pull request fixes the spec and this file together.

A row of 05.1 that gives a directory is checked by one main name of that directory.
-/

open Polynomial

-- 1.2.1: induction and well-founded recursion
#check @Nat.rec
#check @WellFounded
#check @Nat.strong_induction_on

-- 1.2.2: logarithms, powers and real numbers
#check @Real.log
#check @Real.logb
#check @Real.rpow
#check @Nat.log
#check @Nat.clog

-- 1.2.3: sums and products
#check @Finset.sum
#check @Finset.prod
#check @Finset.sum_range_succ
#check @Finset.sum_comm

-- 1.2.4: floor, ceiling, mod and gcd
#check @Int.floor
#check @Int.ceil
#check @Int.fract
#check @Int.emod
#check @Nat.gcd
#check @Int.gcd
#check @ZMod

-- 1.2.4: primes and the totient
#check @Nat.Prime
#check @Nat.totient
#check @Nat.ModEq
#check @ZMod.pow_card_sub_one_eq_one
#check @Nat.ModEq.pow_totient

-- 1.2.5: factorials
#check @Nat.factorial
#check @Nat.descFactorial
#check @Nat.ascFactorial
#check @Real.Gamma

-- 1.2.5: Stirling's formula, Analysis/SpecialFunctions/Stirling.lean
#check @Stirling.stirlingSeq
#check @Stirling.tendsto_stirlingSeq_sqrt_pi

-- 1.2.6: binomial coefficients
#check @Nat.choose
#check @Ring.choose
#check @Nat.add_choose_eq

-- 1.2.6: Stirling numbers
#check @Nat.stirlingFirst
#check @Nat.stirlingSecond
#check @Nat.pow_eq_sum_stirlingSecond_mul_descFactorial

-- 1.2.7: harmonic numbers, NumberTheory/Harmonic/
#check @harmonic
#check @Real.eulerMascheroniConstant

-- 1.2.8: Fibonacci numbers
#check @Nat.fib
#check @Real.goldenRatio
#check @Real.coe_fib_eq

-- 1.2.9: generating functions, RingTheory/PowerSeries/
#check @PowerSeries
#check @PowerSeries.subst
#check @PowerSeries.exp
#check @PowerSeries.derivative

-- 1.2.10: probability on finite spaces
#check @PMF
#check @ProbabilityTheory.variance
#check @ProbabilityTheory.iIndepFun
#check @Finset.expect

-- 1.2.11: asymptotics
#check @Asymptotics.IsBigO
#check @Asymptotics.IsLittleO
#check @Asymptotics.IsTheta
#check @Asymptotics.IsEquivalent
#check @Filter.atTop

-- 1.2.11: Bernoulli numbers
#check @_root_.bernoulli
#check @bernoulli'
#check @Polynomial.bernoulli

-- 1.3.3 and 5.1: permutations
#check @Equiv.Perm
#check @Equiv.Perm.cycleType
#check @Equiv.Perm.sign
#check @Fintype.card_perm

-- 2.3: trees
#check @Tree
#check @catalan

-- 2.3.4: graphs
#check @SimpleGraph
#check @SimpleGraph.Walk
#check @SimpleGraph.IsTree

-- 3.2 and 4.3: modular arithmetic
#check @ZMod.pow_totient
#check @orderOf

-- 4.5.4: primality
#check @Nat.primeCounting
#check @lucas_lehmer_sufficiency

-- 4.6: polynomials
#check @Polynomial
#check @Polynomial.divByMonic
#check @EuclideanDomain.gcd
#check @GaloisField
#check @Irreducible

-- 5.1.2 and 7.2.1.4: partitions
#check @Nat.Partition
#check @YoungDiagram

-- 7.1: bits
#check @Nat.testBit
#check @Nat.xor
#check @Nat.land
#check @Nat.shiftLeft
#check @BitVec

-- 7.1.1: Boolean functions
#check @Fintype.card

-- 7.2.2: graph search
#check @SimpleGraph.Walk.IsHamiltonian
#check @SimpleGraph.Coloring
