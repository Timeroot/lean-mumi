import MumiTests.IRUpper
import MumiTests.IRLower
import MumiTests.IRMutual
import MumiTests.IRShapes
import MumiTests.IRImport
import Lean

set_option Elab.async false

open Lean in
run_meta do
  let env ← getEnv
  let some (.axiomInfo info) := env.find? ``IR.mahlo | throwError "missing IR.mahlo"
  let [u] := info.levelParams | throwError "IR.mahlo must have one universe parameter"
  unless info.type == mkConst ``IR.Reflection [.param u, .succ (.param u)] do
    throwError "IR.mahlo must have exactly the successor-universe reflection type"
  let upper := #[`IRUpper, `IRPatternsUpper, `IRMutualUpper, `IRShapesUpper, `IRModuleUpper]
  let lower := #[`IRLower, `IRMutualLower, `IRShapesLower, `IRModuleLower]
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    let userName := privateToUserName n
    if (upper ++ lower).any (·.isPrefixOf userName) then acc.push n else acc
  unless names.size > 200 do throwError "IR audit did not find the generated declarations"
  let mut mahloUsers : Nat := 0
  for n in names do
    let axioms ← collectAxioms n
    let isLower := lower.any (·.isPrefixOf (privateToUserName n))
    -- `injEq` is stated by `propext` from `inj`, as Lean states its own, whether
    -- the constructor is the kernel's or a definition over the encoding
    let stockInjectivity := n.getString! == "injEq"
    -- a compiled copy's `@[csimp]` lemma `@r = @r._mumi_impl` (`Mumi.CompileRecursors`) is an
    -- equation of functions, so by `funext`, as Lean's own `@[csimp]` lemmas are; nothing but the
    -- code generator reads it
    let csimpLemma := n.getString! == "_mumi_impl_eq"
    for a in axioms do
      -- lower mode: the reflection axiom, and `funext` (`Quot.sound`) in deriving the closure
      -- of its flagged stages from the axiom's (`IR.model`); on the nightly kernel, also
      -- `Classical.choice` (`propext` with it), by which `Acc.rec'` and `WellFounded.fix` are
      -- stated (lean4#14892), the stage engine's recursion
      unless (isLower && (a == ``IR.mahlo || a == ``Quot.sound || a == ``Classical.choice || a == ``propext)) || (stockInjectivity && a == ``propext) ||
          (csimpLemma && a == ``Quot.sound) do
        throwError "Unexpected axiom {a} in generated IR declaration {n}"
    if axioms.contains ``IR.mahlo then mahloUsers := mahloUsers + 1
  unless mahloUsers > 0 do throwError "IR audit missed the lower mode"
  logInfo m!"Audited {names.size} IR declarations; {mahloUsers} use the single IR.mahlo axiom (with funext). Upper mode is axiom-free apart from constructor injEq lemmas."

/-- info: 'IRUpper.U.rec' does not depend on any axioms -/
#guard_msgs in
#print axioms IRUpper.U.rec

/-- info: 'IRLower.U.rec' depends on axioms: [Classical.choice, IR.mahlo, Quot.sound] -/
#guard_msgs in
#print axioms IRLower.U.rec

/-- info: 'IRMutualLower.Ctx.casesOn' depends on axioms: [Classical.choice, IR.mahlo, Quot.sound] -/
#guard_msgs in
#print axioms IRMutualLower.Ctx.casesOn
