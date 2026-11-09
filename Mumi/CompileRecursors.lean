/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
module

public import Lean.Compiler.ImplementedByAttr
public import Lean.Compiler.LCNF.PhaseExt
public import Lean.Meta.Basic
public import Lean.AddDecl
public import Lean.Compiler.NoncomputableAttr

/-!
# Running the recursors

Lean's code generator compiles a `casesOn` but not a kernel recursor, so every
eliminator a block publishes on top of one -- `X.rec` over `X._ind.rec`, a
`casesOn` cut out of `X.rec`, the recursion of a nested copy -- is left
uncompiled, and so is anything a writer defines with them.

After a block is declared, each kernel recursor it brought gets a compiled
companion, as Mathlib's `compile_inductive%` writes one: the major premise taken
apart by its inductive's `casesOn`, each case the recursor's own computation rule
there, the recursive calls going to the companions.  The recursors of one kernel
block call one another (a nested one's call the main one's), so they are one
`mutual` of `unsafe` definitions, wired in by `implemented_by`.  Then whatever the
block declared that did not compile is compiled again, until nothing more does.
A companion that does not compile is dropped, and the recursor stays as it was.
-/

public section

open Lean Meta

namespace Mumi

/-- The name of the compiled companion of `r`: private to this module where `r` is imported, as
every module that needs one makes its own (an imported constant takes no `implemented_by`). -/
def recImplName (env : Environment) (r : Name) : Name :=
  if env.isImportedConst r then mkPrivateName env (r ++ `_mumi_impl) else r ++ `_mumi_impl

/-- The companion of the recursor `rv`, its own recursors (`recs`) called through their
companions: `J.casesOn` at the major premise, each case the rule there. -/
def recCompanion (rv : RecursorVal) (recs : Array Name) : MetaM Expr := do
  let env ← getEnv
  let us := rv.levelParams.map mkLevelParam
  forallTelescope (rv.type) fun xs body => do
    let np := rv.numParams
    let nm := rv.numMotives
    let nmin := rv.numMinors
    let fixed := xs.extract 0 (np + nm + nmin)
    let some major := xs.back? | throwError "`{rv.name}` has no major premise"
    let majTy ← whnf (← inferType major)
    let .const j jus := majTy.getAppFn | throwError "`{rv.name}`'s major is not an inductive's"
    let jinfo ← getConstInfoInduct j
    let jargs := majTy.getAppArgs
    let motive := body.getAppFn
    unless motive.isFVar do throwError "`{rv.name}` does not end at a motive"
    let lvl ← forallTelescope (← inferType motive) fun _ s => match s with
      | .sort l => pure l
      | _ => throwError "`{rv.name}`'s motive is not into a sort"
    let cases := j ++ `casesOn
    let casesInfo ← getConstInfo cases
    let casesLvls := if casesInfo.levelParams.length == jus.length + 1 then lvl :: jus else jus
    let swap (e : Expr) : Expr := e.replace fun
      | .const n ls => if recs.contains n then some (.const (recImplName env n) ls) else none
      | _ => none
    let mut minors := #[]
    for c in jinfo.ctors do
      let some rule := rv.rules.find? (·.ctor == c) | throwError "`{rv.name}` has no rule at `{c}`"
      let rhs := (rule.rhs.instantiateLevelParams rv.levelParams us).beta fixed
      minors := minors.push (swap rhs)
    let value := mkAppN (mkConst cases casesLvls)
      (jargs.extract 0 jinfo.numParams ++ #[motive] ++ jargs.extract jinfo.numParams jargs.size ++
        #[major] ++ minors)
    mkLambdaFVars xs value

/-- Compiled companions for the recursors `rvs` of one kernel block, each wired to its
recursor by `implemented_by` where the recursor is this module's. -/
def compileRecursorGroup (rvs : Array RecursorVal) : MetaM Unit := do
  let names := rvs.map (·.name)
  let saved ← getEnv
  let recImplName := recImplName saved
  if rvs.all (saved.contains <| recImplName ·.name) then return
  try
    let mut defns : List DefinitionVal := []
    for rv in rvs do
      let value ← recCompanion rv names
      let d : DefinitionVal :=
        { name := recImplName rv.name, levelParams := rv.levelParams, type := rv.type, value,
          hints := .opaque, safety := .unsafe }
      defns := defns ++ [d]
    let decl := match defns with
      | [d] => Declaration.defnDecl d
      | l => Declaration.mutualDefnDecl l
    addDecl decl
    compileDecl decl (logErrors := false)
    for rv in rvs do
      if (← Compiler.LCNF.getImpureSignature? (recImplName rv.name)).isNone then
        throwError "the companion of `{rv.name}` did not compile"
    for rv in rvs do
      unless saved.isImportedConst rv.name do Lean.setImplementedBy rv.name (recImplName rv.name)
  catch _ =>
    setEnv saved

/-- Compiled companions for every recursor `e` mentions and those of its kernel block, where
they have none yet: what is about to be compiled over a recursor runs. -/
def ensureRecCompanions (e : Expr) : MetaM Unit := do
  for n in e.getUsedConstants do
    let env ← getEnv
    let some (.recInfo rv) := env.find? n | continue
    if (Compiler.getImplementedBy? env n).isSome || env.contains (recImplName env n) then continue
    let some first := rv.all.head? | continue
    let some (.inductInfo ii) := env.find? first | continue
    let mut names := rv.all.map (· ++ `rec)
    for k in [1:ii.numNested + 1] do names := names ++ [Name.str first ("rec_" ++ toString k)]
    let rvs := names.toArray.filterMap fun r => match env.find? r with
      | some (.recInfo v) => some v
      | _ => none
    compileRecursorGroup rvs

/-- Where definition `d` is over an imported recursor, which takes no `implemented_by`: `d`
implemented by itself with the recursor's companion in its place. -/
def implementOverImported (d : DefinitionVal) : MetaM Unit := do
  let env ← getEnv
  let imported := d.value.getUsedConstants.filter fun n =>
    env.isImportedConst n && (match env.find? n with | some (.recInfo _) => true | _ => false) && (Compiler.getImplementedBy? env n).isNone
  if imported.isEmpty || (Compiler.getImplementedBy? env d.name).isSome then return
  let env ← getEnv
  unless imported.all (env.contains <| recImplName env ·) do return
  let impl := d.name ++ `_mumi_impl
  let value := d.value.replace fun
    | .const n ls => if imported.contains n then some (.const (recImplName env n) ls) else none
    | _ => none
  let saved ← getEnv
  try
    let decl := Declaration.defnDecl { d with name := impl, value, hints := .opaque, safety := .unsafe }
    addDecl decl
    compileDecl decl (logErrors := false)
    if (← Compiler.LCNF.getImpureSignature? impl).isNone then throwError "no companion"
    Lean.setImplementedBy d.name impl
  catch _ => setEnv saved

/-- What `e` is over made to run first: its recursors given companions, and each definition it
uses that was declared without being compiled compiled, as far down as that goes. -/
partial def prepareCompile (e : Expr) (seen : IO.Ref NameSet) : MetaM Unit := do
  ensureRecCompanions e
  for n in e.getUsedConstants do
    if (← seen.get).contains n then continue
    seen.modify (·.insert n)
    let env ← getEnv
    let some (.defnInfo d) := env.find? n | continue
    unless d.safety == .safe && !isNoncomputable env n do continue
    if n.components.any ([`below, `brecOn, `binductionOn, `ibelow, `noConfusionType].contains ·) then
      continue
    if (← Compiler.LCNF.getImpureSignature? n).isSome then continue
    if (Compiler.getImplementedBy? env n).isSome then continue
    prepareCompile d.value seen
    implementOverImported d
    try compileDecl (.defnDecl d) (logErrors := false) catch _ => pure ()

/-- `compileDecl`, what its definitions are over made to run first (`prepareCompile`). -/
def compileDeclRunning (decl : Declaration) : MetaM Unit := do
  let seen ← IO.mkRef {}
  match decl with
  | .defnDecl d =>
    prepareCompile d.value seen
    implementOverImported d
  | .mutualDefnDecl ds => for d in ds do prepareCompile d.value seen
  | _ => pure ()
  compileDecl decl (logErrors := false)

/-- The definition `name` compiled (`compileDeclRunning`), and `noncomputable` only if that fails. -/
def compileOrNoncomputable (name : Name) : MetaM Unit := do
  if let some (.defnInfo d) := (← getEnv).find? name then
    try compileDeclRunning (.defnDecl d) catch _ => pure ()
  if (← Compiler.LCNF.getImpureSignature? name).isNone then
    modifyEnv (addNoncomputable · name)

/-- What the block declared since `before`: each kernel recursor given a compiled companion,
then each definition that did not compile compiled again, until nothing more does. -/
def compileSince (before : Environment) : MetaM Unit := do
  let env ← getEnv
  let fresh := env.constants.map₂.foldl (init := #[]) fun acc n ci =>
    if before.contains n then acc else acc.push ci
  -- the recursors, by kernel block
  let mut groups : Array (List Name × Array RecursorVal) := #[]
  for ci in fresh do
    let .recInfo rv := ci | continue
    if (Compiler.getImplementedBy? env rv.name).isSome then continue
    match groups.findIdx? (·.1 == rv.all) with
    | some i => groups := groups.modify i fun (a, rs) => (a, rs.push rv)
    | none => groups := groups.push (rv.all, #[rv])
  if groups.isEmpty then return
  for (_, rvs) in groups do compileRecursorGroup rvs
  -- what was built on them, until nothing more compiles
  -- but not what Lean builds for structural recursion, which it leaves uncompiled and never runs
  let structural (n : Name) : Bool := n.components.any fun c =>
    [`below, `brecOn, `binductionOn, `ibelow, `noConfusionType].contains c
  let mut pending := fresh.filterMap fun
    | .defnInfo d =>
      if d.safety == .safe && !isNoncomputable env d.name && !structural d.name then some d else none
    | _ => none
  pending ← pending.filterM fun d => do return (← Compiler.LCNF.getImpureSignature? d.name).isNone
  -- each round tries only what uses something that has come to run: a recursor given a
  -- companion, or a definition the round before compiled
  let mut running : NameSet := {}
  for (_, rvs) in groups do
    for rv in rvs do
      if (Compiler.getImplementedBy? (← getEnv) rv.name).isSome then running := running.insert rv.name
  while !running.isEmpty && !pending.isEmpty do
    let mut next : NameSet := {}
    let mut rest := #[]
    for d in pending do
      unless d.value.getUsedConstants.any running.contains do
        rest := rest.push d
        continue
      try compileDecl (.defnDecl d) (logErrors := false) catch _ => pure ()
      if (← Compiler.LCNF.getImpureSignature? d.name).isSome then next := next.insert d.name
      else rest := rest.push d
    running := next
    pending := rest

end Mumi
