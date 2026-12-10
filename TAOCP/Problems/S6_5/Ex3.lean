/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib
import TAOCP.V3.S6_5

/-!
# Exercise 6.5-3 [19]

With the superimposed codes of Table 2, the exercise asks which inclusive queries bring (a) Old-Fashioned Sugar Cookies and (b) Oatmeal-Date Bars among the false drops. A query is a set of flavorings, and `FalseDrop R Q` of the section file says that the code of `Q` lies inside the code of the record `R` while `R` lacks a flavoring of `Q`.

The answer: (a) exactly the queries made of anise seed, honey, nutmeg and vanilla that name anise seed or honey; (b) none.

Kind: K3.
-/

namespace TAOCP.S6_5.Ex3

open Flavor

def statement : Prop :=
  (∀ Q : Finset Flavor, FalseDrop sugarCookies Q ↔
      Q ⊆ {anise, honey, nutmeg, vanilla} ∧ (anise ∈ Q ∨ honey ∈ Q)) ∧
    ∀ Q : Finset Flavor, ¬ FalseDrop dateBars Q

end TAOCP.S6_5.Ex3
