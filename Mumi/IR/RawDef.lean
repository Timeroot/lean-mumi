/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Compiler.NoncomputableAttr

/-!
# Proofs that compute

`raw_def n : T := v` adds the definition `n` as elaborated and compiles it,
nothing more.  A
`def` abstracts every nontrivial proof in its value into an auxiliary theorem,
and `Meta` never unfolds a theorem; the kernel does.  A proof that a
recursion recurses on has to unfold for that recursion to reduce, so the
lower-mode IR states its well-foundedness proofs this way, and `rfl` and
`decide` see through them as the kernel does.  It takes binders as a `def`
does, and no `variable`s.
-/

public section

namespace Mumi.IR

open Lean Elab Command Term Meta

syntax (name := rawDef) (docComment)? "raw_def " ident (ppSpace bracketedBinder)* " : " term " := " term : command

@[command_elab rawDef] meta def elabRawDef : CommandElab := fun stx => do
  let name ← resolveNameForDeclaration stx[2]
  liftTermElabM do
    let (type, value) ← elabBinders stx[3].getArgs fun xs => do
      let type ← elabType stx[5]
      synthesizeSyntheticMVarsNoPostponing
      let value ← elabTermEnsuringType stx[7] type
      synthesizeSyntheticMVarsNoPostponing
      let type ← instantiateMVars type
      let value ← instantiateMVars value
      return (← mkForallFVars xs type, ← mkLambdaFVars xs value)
    let type ← levelMVarToParam type
    let value ← levelMVarToParam value
    let type ← instantiateMVars type
    let value ← instantiateMVars value
    if type.hasMVar || value.hasMVar then throwError "raw_def: could not infer everything in{indentExpr value}"
    let lps := (collectLevelParams (collectLevelParams {} type) value).params
    let scopeLevels := (← getLevelNames).reverse.filter lps.contains
    let levelParams := scopeLevels ++ (lps.toList.filter (!scopeLevels.contains ·))
    let decl := Declaration.defnDecl { name, levelParams, type, value, hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe }
    -- exposed, as `@[expose]` would: what reduces through it has to see its body
    addDecl decl (forceExpose := true)
    -- a value with code compiles, as a `def`'s does; failing that it is `noncomputable`
    unless ← isProp type do
      try compileDecl decl (logErrors := false)
      catch _ => modifyEnv (addNoncomputable · name)
    if let some doc := stx[0].getOptional? then addDocString name (mkNullNode #[]) ⟨doc⟩
where
  resolveNameForDeclaration (id : Syntax) : CommandElabM Name := do
    return (← getCurrNamespace) ++ id.getId

end Mumi.IR
