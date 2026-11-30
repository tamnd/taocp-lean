/-
Copyright (c) 2026 The taocp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import TAOCP.Algorithm.CompMethod

/-!
# The `knuth_algorithm` command

The book gives an algorithm as a list of numbered steps. Each step changes some variables, and then it goes to a named step, stops, or goes on to the next step. The command `knuth_algorithm` takes an algorithm in this form and writes it as a `CompMethod` (spec 06.2). One step of the book is one transition of the method, so the step counts of the book are counts of transitions.

An example, for Algorithm 1.1E:

```
knuth_algorithm E (m n : ℕ) : ℕ requires 0 < m ∧ 0 < n where
  var r : ℕ := 0
  E1 "Divide." r := m % n
  E2 "Test the remainder." if r = 0 then halt n
  E3 "Shift." m := n; n := r; goto E1
```

The spec writes the conditions on the input as binders such as `(hm : 0 < m)`. The command takes them as one `requires` clause instead, because a binder for a proof is not a variable of the store.

The command makes a namespace `E` with these declarations:

* `Label`: the step labels and the label `done` of the output states;
* `Store`: the parameters, the variables and the field `result`, which holds the output;
* `State`: the type `Label × Store`;
* `step`: the transition function, one step of the book;
* `start`: the input state for the given parameters, at the first step with `result := default`;
* `method`: the algorithm as a `CompMethod`, with the inputs that satisfy `requires`;
* `atLabel l`: the states at the label `l`, a decidable set;
* `run`, `ticks l x k` (the number of the first `k` states at `l`), `count` and `output`.

A step is a list of statements, separated by `;`:

* `x := e` sets the variable `x` to the value of `e`; the statements of one step run in order;
* `goto L` ends the step and goes to step `L`;
* `halt v` ends the step, sets `result` to `v` and goes to `done`;
* `if c then s` and `if c then s else t` run `s` (or `t`) and then the rest of the step.

A step that does not end with `goto` or `halt` goes on to the next step, and the last step goes to `done`. The transition function is computable, so `decide` evaluates a run on a given input.
-/

namespace TAOCP.KnuthAlgorithm

open Lean

declare_syntax_cat kstmt

syntax ident " := " term : kstmt
syntax "goto " ident : kstmt
syntax "halt " term : kstmt
syntax "if " term " then " kstmt (" else " kstmt)? : kstmt

syntax kstep := withPosition(ident str sepBy1(kstmt, "; "))
syntax kvar := withPosition("var " ident " : " term " := " term)
syntax kparam := "(" ident+ " : " term ")"

/-- Write an algorithm in the step format of the book as a `CompMethod`. See the module documentation. -/
syntax (name := knuthAlgorithm) "knuth_algorithm " ident kparam* " : " term
  (" requires " term)? " where" ppLine kvar* kstep+ : command

/-- The anonymous constructor of the store, with the current values of the variables. -/
def storeTerm (vars : Array Ident) (res : Ident) : MacroM Term := do
  let elems : Array Term := (vars.push res).map fun v => (v : Term)
  `(⟨$elems,*⟩)

/-- The label `Label.l` of the generated namespace. -/
def labelIdent (l : Name) : Ident := mkIdent (`Label ++ l)

/-- Compile the statements of one step, with `next` as the label after the step. -/
partial def compileStmts (vars : Array Ident) (res : Ident) (next : Ident) :
    List (TSyntax `kstmt) → MacroM Term
  | [] => do
    let st ← storeTerm vars res
    `(($next, $st))
  | s :: rest => do
    match s with
    | `(kstmt| $x:ident := $e) => do
      let k ← compileStmts vars res next rest
      `(let $x := $e; $k)
    | `(kstmt| goto $l) => do
      let st ← storeTerm vars res
      `(($(labelIdent l.getId), $st))
    | `(kstmt| halt $v) => do
      let st ← storeTerm vars res
      `(let $res := $v; ($(labelIdent `done), $st))
    | `(kstmt| if $c then $t $[else $u]?) => do
      let a ← compileStmts vars res next (t :: rest)
      let b ← match u with
        | some u => compileStmts vars res next (u :: rest)
        | none => compileStmts vars res next rest
      `(if $c then $a else $b)
    | _ => Macro.throwUnsupported

macro_rules
  | `(knuth_algorithm $name:ident $ps:kparam* : $outTy $[requires $req]? where
      $vs:kvar* $ss:kstep*) => do
    -- The parameters, with their types.
    let mut params : Array (Ident × Term) := #[]
    for p in ps do
      match p with
      | `(kparam| ($xs:ident* : $ty)) => for x in xs do params := params.push (x, ty)
      | _ => Macro.throwUnsupported
    -- The local variables, with their types and initial values.
    let mut locals : Array (Ident × Term × Term) := #[]
    for v in vs do
      match v with
      | `(kvar| var $x:ident : $ty := $e) => locals := locals.push (x, ty, e)
      | _ => Macro.throwUnsupported
    -- The steps.
    let mut steps : Array (Ident × Array (TSyntax `kstmt)) := #[]
    for s in ss do
      match s with
      | `(kstep| $l:ident $_:str $body;*) => steps := steps.push (l, body.getElems)
      | _ => Macro.throwUnsupported
    let res := mkIdent `result
    let vars : Array Ident := params.map (·.1) ++ locals.map (·.1)
    let fieldNames : Array Ident := vars.push res
    let fieldTypes : Array Term := params.map (·.2) ++ locals.map (·.2.1) |>.push outTy
    let labelId := mkIdent `Label
    let storeId := mkIdent `Store
    let stateId := mkIdent `State
    let stepId := mkIdent `step
    let startId := mkIdent `start
    let methodId := mkIdent `method
    let atLabelId := mkIdent `atLabel
    let doneId := mkIdent `done
    let ctors : Array Ident := steps.map (·.1) |>.push doneId
    let ctorStx ← ctors.mapM fun c => `(Parser.Command.ctor| | $c:ident)
    let labelCmd ← `(command|
      /-- The step labels, and `done` for the output states. -/
      inductive $labelId:ident where
        $ctorStx:ctor*
        deriving DecidableEq, Repr)
    let storeCmd ← `(command|
      /-- The parameters, the variables and the output. -/
      structure $storeId:ident where
        $[($fieldNames : $fieldTypes)]*
        deriving DecidableEq, Repr)
    let stateCmd ← `(command|
      /-- A state is a step label and a store. -/
      abbrev $stateId:ident := $labelId × $storeId)
    -- One match alternative for each step.
    let pat ← storeTerm vars res
    let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
    for i in [0:steps.size] do
      let (l, body) := steps[i]!
      let next := if i + 1 < steps.size then labelIdent steps[i + 1]!.1.getId
        else labelIdent `done
      let rhs ← compileStmts vars res next body.toList
      alts := alts.push (← `(Parser.Term.matchAltExpr| | ($(labelIdent l.getId), $pat) => $rhs))
    let s := mkIdent `s
    alts := alts.push (← `(Parser.Term.matchAltExpr| | ($(labelIdent `done), $s) => ($(labelIdent `done), $s)))
    let stepCmd ← `(command|
      set_option linter.unusedVariables false in
      /-- One step of the algorithm. -/
      def $stepId:ident : $stateId → $stateId := fun q => match q with $alts:matchAlt*)
    let paramBinders ← params.mapM fun (x, ty) => `(Parser.Term.bracketedBinderF| ($x : $ty))
    let inits : Array Term := params.map (fun (x, _) => (x : Term)) ++ locals.map (·.2.2)
    let firstLabel := labelIdent steps[0]!.1.getId
    let dflt ← `(default)
    let startElems : Array Term := inits.push dflt
    let startCmd ← `(command|
      /-- The input state for the given parameters. -/
      def $startId:ident $paramBinders:bracketedBinder* : $stateId :=
        ($firstLabel, ⟨$startElems,*⟩))
    let reqTerm : Term ← match req with
      | some r => pure r
      | none => `(True)
    let q := mkIdent `q
    let startApp ← `($startId $(params.map (fun (x, _) => (x : Term)))*)
    let mut inputProp ← `($reqTerm ∧ $q = $startApp)
    for (x, ty) in params.reverse do
      inputProp ← `(∃ $x:ident : $ty, $inputProp)
    let methodCmd ← `(command|
      /-- The algorithm as a computational method. The inputs are the start states of the parameters that satisfy the condition of the algorithm. -/
      @[reducible] def $methodId:ident : TAOCP.CompMethod where
        Q := $stateId
        I := {$q:ident | $inputProp}
        Ω := {$q:ident | ($q : $stateId).1 = $(labelIdent `done)}
        f := $stepId
        fixes := by
          rintro ⟨l, s⟩ (h : l = $(labelIdent `done))
          subst h
          rfl)
    let doneL := labelIdent `done
    let decOmega ← `(command|
      instance : DecidablePred (· ∈ ($methodId).Ω) := fun q =>
        inferInstanceAs (Decidable ((q : $stateId).1 = $doneL)))
    let atLabelCmd ← `(command|
      /-- The states at the label `l`. -/
      def $atLabelId:ident (l : $labelId) : Set $stateId := {q | q.1 = l})
    let decAt ← `(command|
      instance (l : $labelId) : DecidablePred (· ∈ $atLabelId l) := fun q =>
        inferInstanceAs (Decidable (q.1 = l)))
    let runCmd ← `(command|
      /-- The state after `k` steps from `x`. -/
      def $(mkIdent `run):ident (x : $stateId) (k : ℕ) : $stateId := ($methodId).run x k)
    let ticksCmd ← `(command|
      /-- The number of the states at `l` among the first `k` states from `x`. -/
      def $(mkIdent `ticks):ident (l : $labelId) (x : $stateId) (k : ℕ) : ℕ :=
        ($methodId).visits ($atLabelId l) x k)
    let countCmd ← `(command|
      /-- The number of times the step `l` runs in the computation from `x`. -/
      def $(mkIdent `count):ident (l : $labelId) (x : $stateId)
          (h : ($methodId).Terminates x) : ℕ :=
        ($methodId).count ($atLabelId l) x h)
    let outputCmd ← `(command|
      /-- The output of the computation from `x`. -/
      def $(mkIdent `output):ident (x : $stateId) (h : ($methodId).Terminates x) : $outTy :=
        $(mkIdent `Store.result) (($methodId).output x h).2)
    return mkNullNode #[← `(command| namespace $name:ident), labelCmd, storeCmd, stateCmd,
      stepCmd, startCmd, methodCmd, decOmega, atLabelCmd, decAt, runCmd, ticksCmd, countCmd, outputCmd,
      ← `(command| end $name:ident)]

end TAOCP.KnuthAlgorithm
