/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Logic.Step
import TAOCP.MIX.Logic.Frame

/-!
# The MIX program logic

Lemmas for proofs about MIX programs: the step of the machine instruction by instruction, and what each instruction leaves unchanged.

* `TAOCP.MIX.Logic.Step`: the step of the machine and one lemma for each class of instructions.
* `TAOCP.MIX.Logic.Frame`: what an instruction leaves unchanged.
-/
