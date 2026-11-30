/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Assembler.Expr
import TAOCP.MIX.Assembler.Pass
import TAOCP.MIX.Assembler.PassTests
import TAOCP.MIX.Assembler.Syntax
import TAOCP.MIX.Assembler.SyntaxTests

/-!
# The MIXAL assembler (Section 1.3.2)

A MIXAL program as Lean data, a two pass assembler as ordinary functions, and a syntax that parses a block of lines into that data.
-/
