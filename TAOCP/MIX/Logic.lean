/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Logic.Step
import TAOCP.MIX.Logic.Frame
import TAOCP.MIX.Logic.Common
import TAOCP.MIX.Logic.Hoare
import TAOCP.MIX.Logic.Simulation
import TAOCP.MIX.Logic.Example

/-!
# The MIX program logic

A Hoare logic with exact time for MIX programs, proved sound with respect to `State.run`.

* `TAOCP.MIX.Logic.Step`: the step of the machine and one lemma for each class of instructions.
* `TAOCP.MIX.Logic.Frame`: what an instruction leaves unchanged.
* `TAOCP.MIX.Logic.Common`: short forms for ENTi, INCi, DECi, LDA and CMPA.
* `TAOCP.MIX.Logic.Hoare`: the triples, the rules and their soundness.
* `TAOCP.MIX.Logic.Simulation`: a MIX program that simulates an algorithm in step format.
* `TAOCP.MIX.Logic.Example`: the largest of `n` words, with its exact time.
-/
