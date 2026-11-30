/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.MIX.Instr

/-!
# MIXAL expressions and symbol tables (Section 1.3.2)

The data of a MIXAL line and the evaluation of its expressions. An expression is evaluated from left to right, with no precedence. A leading sign applies to the first atom. The operators are `+`, `-`, `*`, `/` (the integer quotient), `//` (the quotient of `x * b ^ 5` by `y`) and `:` (`8 * x + y`, used for fields).

A symbol is either a name or a local symbol: a digit followed by `H` (a definition), `B` (the nearest definition above) or `F` (the nearest definition below). The table keeps the local definitions with the index of their line, so that `B` and `F` can be looked up from any line.

A value must stay below `b ^ 5` in magnitude. A result that does not is an error.
-/

namespace TAOCP.MIX.Asm

variable {b : ℕ}

/-- An atom of an expression: a number, a symbol, or the location counter `*`. -/
inductive Atom where
  /-- A decimal number. -/
  | num (n : ℕ)
  /-- A symbol, possibly a local symbol such as `2B`. -/
  | sym (s : String)
  /-- The value of the location counter. -/
  | star
  deriving DecidableEq, Repr

/-- A binary operator of MIXAL. -/
inductive BinOp where
  | add | sub | mul
  /-- The integer quotient `/`. -/
  | div
  /-- The fractional quotient `//`. -/
  | frac
  /-- The field operator `:`. -/
  | field
  deriving DecidableEq, Repr

/-- An expression: an optional leading minus, an atom, and operators with atoms. -/
structure Expr where
  /-- True for a leading minus. -/
  neg : Bool := false
  /-- The first atom. -/
  first : Atom
  /-- The rest, applied from left to right. -/
  rest : List (BinOp × Atom) := []
  deriving DecidableEq, Repr

/-- One part of an operand: an expression and a field in parentheses, both optional. -/
structure Item where
  /-- The expression. -/
  e : Option Expr := none
  /-- The expression between parentheses. -/
  f : Option Expr := none
  deriving DecidableEq, Repr

/-- The reasons why a line cannot be assembled. -/
inductive ErrKind where
  /-- A symbol that has no value. -/
  | undefined (s : String)
  /-- A symbol that is defined twice. -/
  | duplicate (s : String)
  /-- A value, an address or a field that does not fit. -/
  | range (what : String) (v : ℤ)
  /-- A division by zero. -/
  | divZero
  /-- An operation that is not a MIX instruction or a pseudo operation. -/
  | unknownOp (s : String)
  /-- An operand that does not fit the operation. -/
  | badOperand (msg : String)
  /-- A number that is not a field `8 * L + R`. -/
  | badField (v : ℤ)
  /-- A character that has no MIX code. -/
  | badChar (c : Char)
  /-- A label that is not allowed, such as `2B`. -/
  | badLabel (s : String)
  /-- The program has no `END` line. -/
  | noEnd
  deriving DecidableEq, Repr

/-- The text of an error. -/
def ErrKind.msg : ErrKind → String
  | .undefined s => s!"undefined symbol {s}"
  | .duplicate s => s!"symbol {s} is defined twice"
  | .range w v => s!"{w} out of range: {v}"
  | .divZero => "division by zero"
  | .unknownOp s => s!"unknown operation {s}"
  | .badOperand m => s!"bad operand: {m}"
  | .badField v => s!"{v} is not a field"
  | .badChar c => s!"character {c} has no MIX code"
  | .badLabel s => s!"label {s} is not allowed"
  | .noEnd => "no END line"

/-- The symbol table. Local definitions carry the index of their line. -/
structure Syms where
  /-- Named symbols with their values. -/
  named : List (String × ℤ) := []
  /-- Local definitions `nH`: the digit, the line index and the value, in order of the lines. -/
  locals : List (ℕ × ℕ × ℤ) := []
  deriving DecidableEq, Repr

/-- The digit and the letter of a local symbol such as `2B`. -/
def localKind (s : String) : Option (ℕ × Char) :=
  match s.toList with
  | [d, k] =>
    -- `d` is a digit, so `d.toNat ≥ 48` and the subtraction does not truncate.
    if d.isDigit ∧ (k = 'H' ∨ k = 'B' ∨ k = 'F') then some (d.toNat - 48, k) else none
  | _ => none

/-- The value of a symbol as seen from the line `line`. `nB` is the nearest definition of `nH`
on an earlier line, `nF` the nearest on a later line. -/
def Syms.lookup (t : Syms) (line : ℕ) (s : String) : Option ℤ :=
  match localKind s with
  | some (d, 'B') => ((t.locals.filter fun x => x.1 = d ∧ x.2.1 < line).getLast?).map (·.2.2)
  | some (d, 'F') => ((t.locals.filter fun x => x.1 = d ∧ line < x.2.1).head?).map (·.2.2)
  | some _ => none
  | none => t.named.lookup s

/-- Add the definition of a label at the line `line` with the value `v`. A plain symbol may be
defined once. `nH` may be defined many times. -/
def Syms.define (t : Syms) (line : ℕ) (s : String) (v : ℤ) : Except ErrKind Syms :=
  match localKind s with
  | some (d, 'H') => .ok { t with locals := t.locals ++ [(d, line, v)] }
  | some _ => .error (.badLabel s)
  | none =>
    if (t.named.lookup s).isSome then .error (.duplicate s)
    else .ok { t with named := t.named ++ [(s, v)] }

/-- Where an expression is evaluated, for the byte size `b`: the table, the value of `*` and the line. -/
structure Ctx (b : ℕ) where
  /-- The table. -/
  syms : Syms
  /-- The value of `*`. -/
  loc : ℕ
  /-- The index of the line. -/
  line : ℕ

/-- Check that a value is less than `b ^ 5` in magnitude. -/
def Ctx.check (_c : Ctx b) (v : ℤ) : Except ErrKind ℤ :=
  if v.natAbs < b ^ 5 then .ok v else .error (.range "value" v)

/-- The value of an atom. -/
def Ctx.atom (c : Ctx b) : Atom → Except ErrKind ℤ
  | .num n => c.check n
  | .star => c.check c.loc
  | .sym s =>
    match c.syms.lookup c.line s with
    | some v => .ok v
    | none => .error (.undefined s)

/-- Apply a binary operator. -/
def Ctx.apply (c : Ctx b) (op : BinOp) (x y : ℤ) : Except ErrKind ℤ :=
  match op with
  | .add => c.check (x + y)
  | .sub => c.check (x - y)
  | .mul => c.check (x * y)
  | .div => if y = 0 then .error .divZero else c.check (Int.fdiv x y)
  | .frac => if y = 0 then .error .divZero else c.check (Int.fdiv (x * b ^ 5) y)
  | .field => c.check (8 * x + y)

/-- The value of an expression, from left to right. -/
def Ctx.expr (c : Ctx b) (e : Expr) : Except ErrKind ℤ := do
  let v ← c.atom e.first
  let v := if e.neg then -v else v
  e.rest.foldlM (fun acc p => do c.apply p.1 acc (← c.atom p.2)) v

/-- Shorthand for the expression that is the number `n`. -/
def Expr.ofNat (n : ℕ) : Expr := ⟨false, .num n, []⟩

/-- Shorthand for the expression that is the symbol `s`. -/
def Expr.ofSym (s : String) : Expr := ⟨false, .sym s, []⟩

private def ex (t : Syms) (e : Expr) (line := 5) (loc := 7) : Except ErrKind ℤ :=
  Ctx.expr (b := 64) ⟨t, loc, line⟩ e

-- No precedence: `1 + 2 * 3` is `(1 + 2) * 3`.
example : ex {} ⟨false, .num 1, [(.add, .num 2), (.mul, .num 3)]⟩ = .ok 9 := by decide
-- A leading minus, and `*`.
example : ex {} ⟨true, .num 4, [(.add, .star)]⟩ = .ok 3 := by decide
-- The field `3:5` and the integer quotient.
example : ex {} ⟨false, .num 3, [(.field, .num 5)]⟩ = .ok 29 := by decide
example : ex {} ⟨false, .num 7, [(.div, .num 2)]⟩ = .ok 3 := by decide
-- The fractional quotient `1//2` is half of `b ^ 5`.
example : ex {} ⟨false, .num 1, [(.frac, .num 2)]⟩ = .ok (64 ^ 5 / 2) := by decide
example : ex {} ⟨false, .num 1, [(.div, .num 0)]⟩ = .error .divZero := by decide
example : ex {} (Expr.ofSym "X") = .error (.undefined "X") := by decide
example : ex {} ⟨false, .num 1073741823, [(.add, .num 1)]⟩ = .error (.range "value" (64 ^ 5)) := by
  decide

private def tbl : Syms := { named := [("X", 100)], locals := [(2, 1, 10), (2, 4, 20), (3, 4, 30)] }

-- `2B` and `2F` look for the nearest definition of `2H` before and after the line.
example : ex tbl (Expr.ofSym "2B") 3 = .ok 10 := by decide
example : ex tbl (Expr.ofSym "2B") 5 = .ok 20 := by decide
example : ex tbl (Expr.ofSym "2F") 3 = .ok 20 := by decide
example : ex tbl (Expr.ofSym "2F") 4 = .error (.undefined "2F") := by decide
example : ex tbl (Expr.ofSym "2B") 1 = .error (.undefined "2B") := by decide
example : ex tbl (Expr.ofSym "3B") 5 = .ok 30 := by decide
example : ex tbl (Expr.ofSym "X") = .ok 100 := by decide

example : (tbl.define 9 "X" 1) = .error (.duplicate "X") := by decide
example : (tbl.define 9 "2B" 1) = .error (.badLabel "2B") := by decide

end TAOCP.MIX.Asm
