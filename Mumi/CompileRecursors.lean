/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
module

public import Lean.Compiler.ImplementedByAttr
public import Lean.Compiler.CSimpAttr
public import Lean.Compiler.LCNF.PhaseExt
public import Lean.Meta.Basic
public import Lean.AddDecl
public import Lean.Compiler.NoncomputableAttr
public import Lean.Elab.PreDefinition.Structural.Main
public import Lean.Util.SCC
public import Mumi.Options

/-!
# Running the recursors

Lean's code generator compiles a `casesOn` but not a kernel recursor, so every
eliminator a block publishes on top of one -- `X.rec` over `X._ind.rec`, a
`casesOn` cut out of `X.rec`, the recursion of a nested copy -- is left
uncompiled, and so is anything a writer defines with them.

After a block is declared, each kernel recursor it brought gets a compiled
copy: the major premise taken apart by its inductive's `casesOn`, each case the
recursor's own computation rule there, the recursive calls going to the copies.
The recursors of one kernel block call one another (a nested one's call the main
one's), so their copies are one joint definition.

The copy is a safe definition by structural recursion, as Lean makes one from a
`match`, with a proof that the recursor is it (`@X.rec = @X.rec._mumi_impl`), by
the recursor itself at an equation as motive, each case the computation rule on
both sides; the proof is the copy's `@[csimp]` lemma, so compiled code calls the
copy and the recursor stays as it is.  Where structural recursion does not take
(a `Prop` inductive eliminating into data, which has no `brecOn`) the copy is
`unsafe`, unchecked, and wired in by `implemented_by` instead; where that does
not compile either, the recursor stays uncompiled.

Then whatever the block declared that did not compile is compiled again, until
nothing more does.
-/

public section

open Lean Meta

namespace Mumi

initialize registerTraceClass `Mumi.compile

/-- The name of the compiled copy of `r`: private to this module where `r` is imported, as every
module that needs one makes its own (an imported constant takes no `implemented_by`, and a lemma
about it no `@[csimp]` another module could see the copy of). -/
def recImplName (env : Environment) (r : Name) : Name :=
  if env.isImportedConst r then mkPrivateName env (r ++ `_mumi_impl) else r ++ `_mumi_impl

/-- The name of the lemma `@r = @(recImplName r)`, where the copy is proven. -/
def recImplEqName (env : Environment) (r : Name) : Name :=
  if env.isImportedConst r then mkPrivateName env (r ++ `_mumi_impl_eq) else r ++ `_mumi_impl_eq

/-- The recursors Lean's code generator compiles by itself (`Lean.Compiler.LCNF.toLCNF`). -/
def compiledNatively (r : Name) : Bool :=
  [``Eq.rec, ``Eq.recOn, ``Eq.ndrec, ``HEq.rec, ``HEq.ndrec, ``And.rec, ``Iff.rec, ``False.rec,
    ``Empty.rec].contains r

/-- Compiled code calls `g` for `f`: a `@[csimp]` lemma replaces it. -/
def hasCSimp (env : Environment) (f : Name) : Bool :=
  (Compiler.CSimp.ext.getState env).map.contains f

/-- `n` has compiled code, or compiled code calls something else for it. -/
def isRunning (n : Name) : CoreM Bool := do
  let env ← getEnv
  if hasCSimp env n || (Compiler.getImplementedBy? env n).isSome then return true
  if (← Compiler.LCNF.getImpureSignature? n).isSome then return true
  return (← Compiler.LCNF.getImpureSignature? (Compiler.mkUnsafeRecName n)).isSome

/-- What the compiled code of `n` runs on unchecked: each `implemented_by` met unfolding the
definitions of this module `n` is over, but not past a `@[csimp]` lemma, whose replacement is
proven, nor into what is imported. -/
partial def uncheckedUnder (n : Name) (seen : IO.Ref NameSet) : MetaM (Array (Name × Name)) := do
  if (← seen.get).contains n then return #[]
  seen.modify (·.insert n)
  let env ← getEnv
  if hasCSimp env n || env.isImportedConst n then return #[]
  if let some impl := Compiler.getImplementedBy? env n then return #[(n, impl)]
  let some (.defnInfo d) := env.find? n | return #[]
  -- a proof is erased, never run, whatever it is defined by
  if ← isProp d.type then return #[]
  d.value.getUsedConstants.foldlM (init := #[]) fun acc c => return acc ++ (← uncheckedUnder c seen)

/-- `n` runs, and on nothing unchecked (`uncheckedUnder`). -/
def runsProven (n : Name) : MetaM Bool := do
  unless ← isRunning n do return false
  return (← uncheckedUnder n (← IO.mkRef {})).isEmpty

/-- The body of the copy of the recursor `rv`, its own block's recursors (`recs`) renamed by
`swap`: `J.casesOn` at the major premise, each case the rule there. -/
def recCopyBody (rv : RecursorVal) (recs : Array Name) (swap : Name → Name) : MetaM Expr := do
  let us := rv.levelParams.map mkLevelParam
  forallTelescope rv.type fun xs body => do
    let fixed := xs.extract 0 (rv.numParams + rv.numMotives + rv.numMinors)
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
    -- eta-expanded, as structural recursion refines a `casesOn`'s motive
    let motiveη ← forallTelescope (← inferType motive) fun ys _ => mkLambdaFVars ys (mkAppN motive ys)
    let cases := j ++ `casesOn
    let casesInfo ← getConstInfo cases
    let casesLvls := if casesInfo.levelParams.length == jus.length + 1 then lvl :: jus else jus
    let sw (e : Expr) : Expr := e.replace fun
      | .const n ls => if recs.contains n then some (.const (swap n) ls) else none
      | _ => none
    let mut minors := #[]
    for c in jinfo.ctors do
      let some rule := rv.rules.find? (·.ctor == c) | throwError "`{rv.name}` has no rule at `{c}`"
      minors := minors.push (sw ((rule.rhs.instantiateLevelParams rv.levelParams us).beta fixed))
    mkLambdaFVars xs <| mkAppN (mkConst cases casesLvls)
      (jargs.extract 0 jinfo.numParams ++ #[motiveη] ++ jargs.extract jinfo.numParams jargs.size ++
        #[major] ++ minors)

/-- The safe copies of the recursors `rvs` of one kernel block: one definition by structural
recursion on the major premise, as Lean makes from a `match`, compiled as Lean compiles one. -/
def addSafeCopies (rvs : Array RecursorVal) (swap : Name → Name) : MetaM Unit := do
  let names := rvs.map (·.name)
  let mut preDefs := #[]
  let mut measures := #[]
  for rv in rvs do
    let value ← recCopyBody rv names swap
    let majorPos := rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices
    let fn ← forallTelescope rv.type fun xs _ => mkLambdaFVars xs xs[majorPos]!
    preDefs := preDefs.push ({
      ref := .missing
      kind := Elab.DefKind.«def»
      levelParams := rv.levelParams
      modifiers := {}
      declName := swap rv.name
      binders := .missing
      type := rv.type
      value := value
      termination := default } : Elab.PreDefinition)
    measures := measures.push (some ({ ref := .missing, structural := true, fn } : Elab.TerminationMeasure))
  -- by strongly connected components, callees first, as Lean takes a `mutual`: a copy calling no
  -- copy is no recursion, and structural recursion takes only what calls itself
  let byName := preDefs.zip measures
  let calls (n : Name) : List Name := match byName.find? (·.1.declName == n) with
    | some (d, _) => d.value.foldConsts [] fun c acc => if byName.any (·.1.declName == c) then c :: acc else acc
    | none => []
  for scc in SCC.scc (byName.toList.map (·.1.declName)) calls do
    let group := byName.filter (scc.contains ·.1.declName)
    if let #[(d, _)] := group then
      unless calls d.declName |>.contains d.declName do
        let decl := Declaration.defnDecl {
          name := d.declName
          levelParams := d.levelParams
          type := d.type
          value := d.value
          hints := .abbrev
          safety := .safe }
        addDecl decl
        compileDecl decl (logErrors := false)
        continue
    (Elab.structuralRecursion ({}, {}) (group.map (·.1)) (group.map (·.2))).run'

/-- `@f = @g` from `h : f xs = g xs`, by `funext` over the `xs`, last first. -/
def funextAll (xs : Array Expr) (lhs rhs h : Expr) : MetaM Expr := do
  let mut lhs := lhs
  let mut rhs := rhs
  let mut h := h
  for x in xs.reverse do
    let α ← inferType x
    let T ← inferType lhs
    let f ← mkLambdaFVars #[x] lhs
    let g ← mkLambdaFVars #[x] rhs
    h := mkApp5 (mkConst ``funext [← getLevel α, ← getLevel T]) α (← mkLambdaFVars #[x] T) f g
      (← mkLambdaFVars #[x] h)
    lhs := f
    rhs := g
  return h

/-- The place among its block's motives of the motive the recursor `rv` eliminates into. -/
def motiveIdx (rv : RecursorVal) : MetaM Nat :=
  forallTelescope rv.type fun xs body => do
    let some i := xs.idxOf? body.getAppFn | throwError "`{rv.name}` does not end at a motive"
    return i - rv.numParams

/-- A proof of `@t = @(swap t)`, for the recursor `t` of the block `rvs`: by the recursor at the
motives `fun is x => r … is x = swap r … is x`, each minor premise the computation rule on both
sides -- a minor premise applied to the fields and, at a recursive field, to the recursion, which
is the copy's there by the hypothesis. -/
def proveCopy (rvs : Array RecursorVal) (swap : Name → Name) (t : RecursorVal) : MetaM Expr := do
  let names := rvs.map (·.name)
  let us := t.levelParams.map mkLevelParam
  let byMotive ← rvs.mapM fun rv => return (← motiveIdx rv, rv)
  let sw (e : Expr) : Expr := e.replace fun
    | .const n ls => if names.contains n then some (.const (swap n) ls) else none
    | _ => none
  forallTelescope t.type fun xs _ => do
    let np := t.numParams
    let nm := t.numMotives
    let fixed := xs.extract 0 (np + nm + t.numMinors)
    let mut Ps := #[]
    for i in [:nm] do
      let some (_, rv) := byMotive.find? (·.1 == i) | throwError "no recursor for motive {i} of `{t.name}`"
      Ps := Ps.push (← forallTelescope (← inferType xs[np + i]!) fun ys _ => do
        mkLambdaFVars ys (← mkEq (mkAppN (mkConst rv.name us) (fixed ++ ys))
          (mkAppN (mkConst (swap rv.name) us) (fixed ++ ys))))
    let recP := mkAppN (mkConst t.name (Level.zero :: us.tail!)) (xs.extract 0 np ++ Ps)
    let mut ty ← inferType recP
    let mut minors := #[]
    for (_, rv) in byMotive.qsort (·.1 < ·.1) do
      for rule in rv.rules do
        let .forallE _ mty _ _ := ty | throwError "`{t.name}` has too few minor premises"
        let pf ← forallTelescope mty fun ys _ => do
          let mut ihs := (ys.extract rule.nfields ys.size).toList
          let rhs := (rule.rhs.instantiateLevelParams rv.levelParams us).beta
            (fixed ++ ys.extract 0 rule.nfields)
          let mut eq ← mkEqRefl rhs.getAppFn
          for a in rhs.getAppArgs do
            if (a.find? fun e => e.isConst && names.contains e.constName!).isNone then
              eq ← mkCongrFun eq a
            else
              let ih :: rest := ihs | throwError "`{rv.name}` at `{rule.ctor}`: too few hypotheses"
              ihs := rest
              let h ← lambdaTelescope a fun zs b => funextAll zs b (sw b) (mkAppN ih zs)
              eq ← mkCongr eq h
          mkLambdaFVars ys eq
        minors := minors.push pf
        ty := ty.bindingBody!.instantiate1 pf
    let proof := mkAppN recP (minors ++ xs.extract (np + nm + t.numMinors) xs.size)
    funextAll xs (mkAppN (mkConst t.name us) xs) (mkAppN (mkConst (swap t.name) us) xs) proof

/-- Safe copies of the recursors `rvs` of one kernel block, each proven the recursor and, where the
recursor is this module's, its `@[csimp]` lemma.  Throws, the environment as it was, where
structural recursion or a proof does not take. -/
def provenCopies (rvs : Array RecursorVal) : MetaM Unit := do
  let env ← getEnv
  let swap := recImplName env
  addSafeCopies rvs swap
  for t in rvs do
    unless ← isRunning (swap t.name) do throwError "the copy of `{t.name}` did not compile"
  for t in rvs do
    let us := t.levelParams.map mkLevelParam
    let thm := recImplEqName env t.name
    let type ← mkEq (mkConst t.name us) (mkConst (swap t.name) us)
    let value ← proveCopy rvs swap t
    addDecl <| .thmDecl { name := thm, levelParams := t.levelParams, type, value }
  for t in rvs do
    unless env.isImportedConst t.name do Compiler.CSimp.add (recImplEqName env t.name) .global

/-- Unchecked `unsafe` copies of the recursors `rvs`, for where `provenCopies` does not take, wired
in by `implemented_by` where the recursor is this module's. -/
def unsafeCopies (rvs : Array RecursorVal) : MetaM Unit := do
  let names := rvs.map (·.name)
  let env ← getEnv
  let mut defns : List DefinitionVal := []
  for rv in rvs do
    let value ← recCopyBody rv names (recImplName env)
    let name := recImplName env rv.name
    defns := defns ++ [{ name, levelParams := rv.levelParams, type := rv.type, value, hints := .opaque, safety := .unsafe }]
  let decl := match defns with
    | [d] => Declaration.defnDecl d
    | l => Declaration.mutualDefnDecl l
  addDecl decl
  compileDecl decl (logErrors := false)
  for rv in rvs do
    if (← Compiler.LCNF.getImpureSignature? (recImplName env rv.name)).isNone then
      throwError "the companion of `{rv.name}` did not compile"
  for rv in rvs do
    unless env.isImportedConst rv.name do Lean.setImplementedBy rv.name (recImplName env rv.name)

/-- Compiled copies of the recursors `rvs` of one kernel block: proven (`provenCopies`) where they
can be, else unchecked (`unsafeCopies`), else none. -/
def compileRecursorGroup (rvs : Array RecursorVal) : MetaM Unit := do
  let saved ← getEnv
  if rvs.all (saved.contains <| recImplName saved ·.name) then return
  let some rv := rvs[0]? | return
  -- an inductive predicate: eliminating only into `Prop`, nothing to run; into data, no
  -- structural recursion, which takes no `brecOn` of a proposition
  let some (.inductInfo ind) := saved.find? rv.getMajorInduct | return
  if ← forallTelescopeReducing ind.type fun _ s => return s.isProp then
    if rvs.all (·.levelParams.length == ind.levelParams.length) then return
    try unsafeCopies rvs catch _ => setEnv saved
    return
  try
    unless mumi.provenRecursors.get (← getOptions) do throwError "`mumi.provenRecursors` is off"
    provenCopies rvs
  catch e =>
    trace[Mumi.compile] "no proven copies of {rvs.map (·.name)}: {e.toMessageData}"
    setEnv saved
    try unsafeCopies rvs catch _ => setEnv saved

/-- Compiled copies of every recursor `e` mentions and those of its kernel block, where they have
none yet: what is about to be compiled over a recursor runs. -/
def ensureRecCompanions (e : Expr) : MetaM Unit := do
  for n in e.getUsedConstants do
    let env ← getEnv
    let some (.recInfo rv) := env.find? n | continue
    if compiledNatively n || (Compiler.getImplementedBy? env n).isSome || hasCSimp env n ||
        env.contains (recImplName env n) then
      continue
    let some first := rv.all.head? | continue
    let some (.inductInfo ii) := env.find? first | continue
    let mut names := rv.all.map (· ++ `rec)
    for k in [1:ii.numNested + 1] do names := names ++ [Name.str first ("rec_" ++ toString k)]
    let rvs := names.toArray.filterMap fun r => match env.find? r with
      | some (.recInfo v) => some v
      | _ => none
    compileRecursorGroup rvs

/-- The constants of `e` at their levels, each once. -/
partial def constsAt (e : Expr) (acc : Array (Name × List Level)) : Array (Name × List Level) :=
  match e with
  | .const n ls => if acc.contains (n, ls) then acc else acc.push (n, ls)
  | .app f a => constsAt a (constsAt f acc)
  | .lam _ t b _ | .forallE _ t b _ => constsAt b (constsAt t acc)
  | .letE _ t v b _ => constsAt b (constsAt v (constsAt t acc))
  | .mdata _ b | .proj _ _ b => constsAt b acc
  | _ => acc

/-- Where definition `d` is over an imported recursor, which no `@[csimp]` or `implemented_by` of
this module's can be put on: a copy of `d` with the recursor's copy in its place, and where every
such copy is proven, `d` proven its copy, the lemma `d`'s `@[csimp]`; else `d` implemented by its
copy, unchecked. -/
def implementOverImported (d : DefinitionVal) : MetaM Unit := do
  let env ← getEnv
  if env.isImportedConst d.name then return
  let imported := d.value.getUsedConstants.filter fun n =>
    env.isImportedConst n && !compiledNatively n &&
      (match env.find? n with | some (.recInfo _) => true | _ => false) &&
      (Compiler.getImplementedBy? env n).isNone && !hasCSimp env n
  if imported.isEmpty || (Compiler.getImplementedBy? env d.name).isSome || hasCSimp env d.name then return
  unless imported.all (env.contains <| recImplName env ·) do return
  let impl := d.name ++ `_mumi_impl
  let value := d.value.replace fun
    | .const n ls => if imported.contains n then some (.const (recImplName env n) ls) else none
    | _ => none
  let saved ← getEnv
  if imported.all (env.contains <| recImplEqName env ·) && mumi.provenRecursors.get (← getOptions) then
    try
      let decl := Declaration.defnDecl { d with name := impl, value, hints := .abbrev, safety := .safe }
      addDecl decl
      compileDecl decl (logErrors := false)
      unless ← isRunning impl do throwError "no copy"
      -- `d`'s value at the recursors, and at their copies: congruence at each lemma
      let seen := (constsAt d.value #[]).filter fun (n, _) => imported.contains n
      let proof ← withLocalDeclsDND (← seen.mapM fun (n, ls) => do
          return (`R, (← getConstInfo n).instantiateTypeLevelParams ls)) fun rs => do
        let body := d.value.replace fun
          | .const n ls => (seen.idxOf? (n, ls)).map (rs[·]!)
          | _ => none
        let F ← mkLambdaFVars rs body
        let mut eq ← mkEqRefl F
        for (n, ls) in seen do
          eq ← mkCongr eq (mkConst (recImplEqName env n) ls)
        return eq
      let us := d.levelParams.map mkLevelParam
      let thm := d.name ++ `_mumi_impl_eq
      let type ← mkEq (mkConst d.name us) (mkConst impl us)
      addDecl <| .thmDecl { name := thm, levelParams := d.levelParams, type, value := proof }
      Compiler.CSimp.add thm .global
      return
    catch e =>
      trace[Mumi.compile] "no proven copy of `{d.name}` over {imported}: {e.toMessageData}"
      setEnv saved
  else
    trace[Mumi.compile] "no proven copy of `{d.name}`: {imported.filter fun n => !env.contains (recImplEqName env n)} unproven"
  try
    let decl := Declaration.defnDecl { d with name := impl, value, hints := .opaque, safety := .unsafe }
    addDecl decl
    compileDecl decl (logErrors := false)
    if (← Compiler.LCNF.getImpureSignature? impl).isNone then throwError "no companion"
    Lean.setImplementedBy d.name impl
  catch _ => setEnv saved
/-- Structural recursion's auxiliaries, which Lean leaves uncompiled and never runs. -/
def isStructuralAux (n : Name) : Bool :=
  n.components.any ([`below, `brecOn, `binductionOn, `ibelow, `noConfusionType].contains ·)

/-- What `e` is over made to run first: its recursors given companions, and each definition it
uses that was declared without being compiled compiled, as far down as that goes. -/
partial def prepareCompile (e : Expr) (seen : IO.Ref NameSet) : MetaM Unit := do
  ensureRecCompanions e
  for n in e.getUsedConstants do
    if (← seen.get).contains n then continue
    seen.modify (·.insert n)
    let env ← getEnv
    -- what is imported was compiled where it was declared, or is not this module's to
    if env.isImportedConst n then continue
    let some (.defnInfo d) := env.find? n | continue
    unless d.safety == .safe && !isNoncomputable env n do continue
    if isStructuralAux n then continue
    if ← isRunning n then continue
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
  unless ← isRunning name do
    modifyEnv (addNoncomputable · name)

/-- `k` on each entry of `new` but those in what it shares with `old`, in trie order. -/
private unsafe def foldUnshared {σ : Type} (k : σ → Name → ConstantInfo → σ)
    (old : Option (PersistentHashMap.Node Name ConstantInfo)) (new : PersistentHashMap.Node Name ConstantInfo)
    (acc : σ) : σ :=
  if old.any (ptrEq · new) then acc else
  match new with
  | .collision ks vs _ => (ks.zip vs).foldl (init := acc) fun acc (n, c) => k acc n c
  | .entries es => Id.run do
    let olds : Array (PersistentHashMap.Entry Name ConstantInfo (PersistentHashMap.Node Name ConstantInfo)) :=
      match old with | some (.entries os) => os | _ => #[]
    let mut acc := acc
    for i in [:es.size] do
      match es[i]? with
      | some (.entry n c) => acc := k acc n c
      | some (.ref node) =>
        acc := foldUnshared k (match olds[i]? with | some (.ref o) => some o | _ => none) node acc
      | _ => pure ()
    return acc

private unsafe def addedConstantsImpl (before after : Environment) : Array ConstantInfo :=
  foldUnshared (fun acc n ci => if before.contains n then acc else acc.push ci)
    (some before.constants.map₂.root) after.constants.map₂.root #[]

/-- The constants of this module `after` has and `before` has not.  Run by comparing the two
persistent maps, where `after` grew from `before` a walk of what was added only: this is asked
after every `inductive`, and the file may be long. -/
@[implemented_by addedConstantsImpl]
def addedConstants (before after : Environment) : Array ConstantInfo :=
  after.constants.map₂.foldl (init := #[]) fun acc n ci =>
    if before.contains n then acc else acc.push ci

/-- What the block declared since `before`: each kernel recursor given a compiled copy, then each
definition that did not compile compiled again, until nothing more does. -/
def compileSince (before : Environment) : MetaM Unit := do
  let env ← getEnv
  let fresh := addedConstants before env
  -- the recursors, by kernel block
  let mut groups : Array (List Name × Array RecursorVal) := #[]
  for ci in fresh do
    let .recInfo rv := ci | continue
    if (Compiler.getImplementedBy? env rv.name).isSome || hasCSimp env rv.name then continue
    match groups.findIdx? (·.1 == rv.all) with
    | some i => groups := groups.modify i fun (a, rs) => (a, rs.push rv)
    | none => groups := groups.push (rv.all, #[rv])
  if groups.isEmpty then return
  for (_, rvs) in groups do compileRecursorGroup rvs
  -- what was built on them, until nothing more compiles
  let mut pending := fresh.filterMap fun
    | .defnInfo d =>
      if d.safety == .safe && !isNoncomputable env d.name && !isStructuralAux d.name then some d else none
    | _ => none
  pending ← pending.filterM fun d => return !(← isRunning d.name)
  -- each round tries only what uses something that has come to run: a recursor given a
  -- copy, or a definition the round before compiled
  let mut running : NameSet := {}
  for (_, rvs) in groups do
    for rv in rvs do
      if ← isRunning rv.name then running := running.insert rv.name
  while !running.isEmpty && !pending.isEmpty do
    let mut next : NameSet := {}
    let mut rest := #[]
    for d in pending do
      unless d.value.getUsedConstants.any running.contains do
        rest := rest.push d
        continue
      try compileDecl (.defnDecl d) (logErrors := false) catch _ => pure ()
      if ← isRunning d.name then next := next.insert d.name
      else rest := rest.push d
    running := next
    pending := rest

end Mumi
