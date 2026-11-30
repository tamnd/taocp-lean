/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Lean
import TAOCP.MIX.Assembler.Pass

/-!
# The `mixal` block (Section 1.3.2)

A syntax for MIXAL programs. It only parses the lines into a `Source`, the list of `Line` that the passes work on. Then the passes run at once, for the byte size 64, and an error stops the elaboration at the line that has it.

```
mixal sumArray where
        ORIG 3000
START   ENT1 5
        ENTA 0
«2H»    ADD  ARR-1,1
        DEC1 1
        J1P  «2B»
        STA  RESULT
        HLT
        END  START
```

The syntax follows these rules.
* A line is `LABEL OP ADDRESS`, with the label and the address optional. The address must start on the line of the operation. A line break ends a line.
* The operation is a mnemonic of the MIX model, or `EQU`, `ORIG`, `CON`, `ALF`, `END`. A symbol can not be spelled like one of these, for example `OUT` or `IN`.
* The address is `A,I(F)`. Each of the three is an expression, and any may be missing. An expression is `-`, `+` or nothing, an atom, and then operators with atoms, from left to right. An atom is a number, a symbol or `*`. The operators are `+ - * / // :`.
* A W-value is a list of such parts separated by commas, as `1,3(2:3)`.
* A literal constant is a W-value between `=` signs, as `LDA =100=`.
* `ALF` takes a string of at most five characters.
* A local symbol is written with French quotes: `«2H»` for the label, `«2B»` and `«2F»` for the references.
* A comment is a Lean comment, `--` or `/- -/`.

The command defines `sumArray : Asm.Source`. Use `sumArray.program 64` for the program and `assemble 64 sumArray` for the result with its error.
-/

namespace TAOCP.MIX.Asm

open Lean Parser

/-- Succeeds when the previous token is not followed by a line break. It reads nothing. -/
def checkNoLinebreak : Parser where
  info := epsilonInfo
  fn := fun _ s =>
    if checkTailLinebreak s.stxStack.back then s.mkError "address on the line of the operation"
    else s

@[combinator_formatter checkNoLinebreak] def checkNoLinebreak.formatter :
    PrettyPrinter.Formatter := pure ()

@[combinator_parenthesizer checkNoLinebreak] def checkNoLinebreak.parenthesizer :
    PrettyPrinter.Parenthesizer := pure ()

/-- Whether a name is a MIX mnemonic or a pseudo operation. -/
def isMixOp (s : String) : Bool :=
  (opLookup s).isSome || ["EQU", "ORIG", "CON", "ALF", "END"].contains s

/-- An identifier that is a MIX mnemonic or a pseudo operation. -/
def mixMnemonic : Parser where
  info := identNoAntiquot.info
  fn := fun c s =>
    let iniSz := s.stackSize
    let iniPos := s.pos
    let s := identNoAntiquot.fn c s
    if s.hasError then s
    else
      match s.stxStack.back with
      | .ident _ _ n _ =>
        if isMixOp (n.toString (escape := false)) then s
        else (s.restore iniSz iniPos).mkError "MIX operation"
      | _ => (s.restore iniSz iniPos).mkError "MIX operation"

@[combinator_formatter mixMnemonic] def mixMnemonic.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.identNoAntiquot.formatter

@[combinator_parenthesizer mixMnemonic] def mixMnemonic.parenthesizer :
    PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.identNoAntiquot.parenthesizer

declare_syntax_cat mixAtom
syntax num : mixAtom
syntax ident : mixAtom
syntax "*" : mixAtom

declare_syntax_cat mixBin
syntax "+" : mixBin
syntax "-" : mixBin
syntax "*" : mixBin
syntax "/" : mixBin
syntax "//" : mixBin
syntax ":" : mixBin

declare_syntax_cat mixExpr
syntax ("+" <|> "-")? mixAtom (mixBin mixAtom)* : mixExpr

declare_syntax_cat mixPart
syntax mixExpr ("(" mixExpr ")")? : mixPart
syntax "(" mixExpr ")" : mixPart

declare_syntax_cat mixLit
syntax "=" mixPart,+ "=" : mixLit

-- The operand is written in each line form, because the check for a line break needs the
-- previous token, which a nested category does not see. The check comes right after the
-- operation, so that the previous token is there.
declare_syntax_cat mixLine
syntax (name := lineLab) ident checkNoLinebreak mixMnemonic
  (checkNoLinebreak (mixLit <|> mixPart))? ("," (mixPart)?)* : mixLine
syntax (name := lineNoLab) mixMnemonic
  (checkNoLinebreak (mixLit <|> mixPart))? ("," (mixPart)?)* : mixLine
syntax (name := alfLab) ident checkNoLinebreak mixMnemonic str : mixLine
syntax (name := alfNoLab) mixMnemonic str : mixLine

/-- A block of MIXAL lines, defining a `Source`. -/
syntax (name := mixalCmd) (docComment)? "mixal " ident " where" mixLine* : command


/-- The first error of a program for the byte size `b`, as a line index and a text. -/
def Source.check (b : ℕ) [NeZero b] (src : Source) : Option (ℕ × String) :=
  match assemble (b := b) src with
  | .ok _ => none
  | .error (k, e) => some (k, e.msg)

open Elab Command

/-- The name of an identifier as a string literal. -/
private def nameLit (stx : Syntax) : Term := quote (stx.getId.toString (escape := false))

/-- The children of a repetition, with the groups of each round opened. -/
private def flat (stx : Syntax) : Array Syntax :=
  stx.getArgs.flatMap fun a => if a.isOfKind `group then a.getArgs else #[a]

private def atomTerm (stx : Syntax) : CommandElabM Term :=
  let a := stx[0]
  match a.isNatLit? with
  | some n => `(TAOCP.MIX.Asm.Atom.num $(quote n))
  | none =>
    if a.isIdent then `(TAOCP.MIX.Asm.Atom.sym $(nameLit a)) else `(TAOCP.MIX.Asm.Atom.star)

private def binTerm (stx : Syntax) : CommandElabM Term :=
  match stx[0].getAtomVal with
  | "+" => `(TAOCP.MIX.Asm.BinOp.add)
  | "-" => `(TAOCP.MIX.Asm.BinOp.sub)
  | "*" => `(TAOCP.MIX.Asm.BinOp.mul)
  | "/" => `(TAOCP.MIX.Asm.BinOp.div)
  | "//" => `(TAOCP.MIX.Asm.BinOp.frac)
  | _ => `(TAOCP.MIX.Asm.BinOp.field)

private def exprTerm (stx : Syntax) : CommandElabM Term := do
  let neg : Term ←
    if stx[0].getNumArgs > 0 && stx[0][0][0].getAtomVal == "-" then `(true) else `(false)
  let first ← atomTerm stx[1]
  let rest := flat stx[2]
  let mut ps : Array Term := #[]
  for i in [0:rest.size / 2] do
    ps := ps.push (← `(($(← binTerm rest[2 * i]!), $(← atomTerm rest[2 * i + 1]!))))
  `(TAOCP.MIX.Asm.Expr.mk $neg $first [$ps,*])

private def emptyItem : CommandElabM Term := `(TAOCP.MIX.Asm.Item.mk none none)

private def partTerm (stx : Syntax) : CommandElabM Term := do
  if stx.getNumArgs == 2 then
    let e ← exprTerm stx[0]
    if stx[1].getNumArgs > 0 then
      `(TAOCP.MIX.Asm.Item.mk (some $e) (some $(← exprTerm stx[1][1])))
    else `(TAOCP.MIX.Asm.Item.mk (some $e) none)
  else `(TAOCP.MIX.Asm.Item.mk none (some $(← exprTerm stx[1])))

private def opndTerm (o m : Syntax) : CommandElabM Term := do
  -- `o` holds the first part or the literal, if any. `m` holds the parts after commas.
  let rest := flat m
  let mut lit : Term ← `(none)
  let mut parts : Array Term := #[]
  if o.getNumArgs > 0 then
    if o[0][0].getAtomVal == "=" then
      let ps ← o[0][1].getSepArgs.mapM partTerm
      lit ← `(some [$ps,*])
      parts := parts.push (← emptyItem)
    else parts := parts.push (← partTerm o[0])
  else if rest.size > 0 then parts := parts.push (← emptyItem)
  for i in [0:rest.size / 2] do
    let o := rest[2 * i + 1]!
    parts := parts.push (← if o.getNumArgs > 0 then partTerm o[0] else emptyItem)
  `(TAOCP.MIX.Asm.Opnd.items $lit [$parts,*])

private def lineTerm (stx : Syntax) : CommandElabM Term := do
  if stx.isOfKind choiceKind then
    throwErrorAt stx "a symbol in this line is spelled like an operation"
  let (label, rest) : Term × Array Syntax ←
    if stx.isOfKind ``lineLab || stx.isOfKind ``alfLab then
      pure (← `(some $(nameLit stx[0])), stx.getArgs.extract 1 stx.getNumArgs)
    else pure (← `(none), stx.getArgs)
  let op := nameLit rest[0]!
  let opnd : Term ←
    if stx.isOfKind ``alfLab || stx.isOfKind ``alfNoLab then
      match rest[1]!.isStrLit? with
      | some str => `(TAOCP.MIX.Asm.Opnd.alf $(quote str))
      | none => throwErrorAt stx "ALF takes a string"
    else opndTerm rest[1]! rest[2]!
  `(TAOCP.MIX.Asm.Line.mk $label $op $opnd)

/-- The elaborator of `mixal`: it defines the source, then runs the passes for the byte size 64.
A value that fits for 64 fits for every larger byte size. -/
@[command_elab mixalCmd] unsafe def elabMixal : CommandElab := fun stx => do
  let name := stx[2]
  let lines := stx[4].getArgs
  let terms ← lines.mapM fun l => lineTerm l
  let doc := stx[0]
  let id : Ident := ⟨name⟩
  if doc.getNumArgs > 0 then
    elabCommand (← `($(⟨doc[0]⟩):docComment def $id : TAOCP.MIX.Asm.Source := [$terms,*]))
  else
    elabCommand (← `(def $id : TAOCP.MIX.Asm.Source := [$terms,*]))
  let full := (← getCurrNamespace) ++ name.getId
  let res : Option (ℕ × String) ← liftTermElabM do
    let e ← Term.elabTerm (← `(TAOCP.MIX.Asm.Source.check 64 $(mkIdent full))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let ty ← `(Option (Nat × String))
    Meta.evalExpr (Option (ℕ × String)) (← Term.elabType ty) e
  match res with
  | none => pure ()
  | some (k, msg) => throwErrorAt (lines[k]?.getD stx) "{msg}"

end TAOCP.MIX.Asm
