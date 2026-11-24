import Mumi
import Lean

/-! What a command declared, found by comparing two environments' constants (`Mumi.addedConstants`,
which runs by comparing the two persistent maps where they differ), is what looking at every
constant of the module finds: with the module small and large, after nothing, after one
declaration and after a block, and with the older environment one the newer did not grow from. -/

open Lean Meta Elab Command

/-- The names `Mumi.addedConstants` finds, against those a walk of the whole module does. -/
def checkAdded (before after : Environment) : CoreM Nat := do
  let names (cs : Array ConstantInfo) := cs.map (·.name) |>.qsort Name.lt
  let slow := after.constants.map₂.foldl (init := #[]) fun acc n ci =>
    if before.contains n then acc else acc.push ci
  let fast := Mumi.addedConstants before after
  unless names fast == names slow do
    throwError "{names fast}\nfound, and there are\n{names slow}"
  return fast.size

/-- The command, which declares `n` constants at least. -/
elab "check_added " n:num c:command : command => do
  let before ← getEnv
  elabCommand c
  let found ← liftCoreM <| do checkAdded before (← getEnv)
  unless n.getNat ≤ found do throwError "{found} constants, of {n.getNat} at least"

run_cmd liftCoreM do
  let env ← getEnv
  unless (← checkAdded env env) == 0 do throwError "constants added by nothing"

check_added 1 def addedOne : Nat := 0
check_added 4 inductive AddedTree | leaf | node (l : List AddedTree)

def addMany (tag : Name) (n : Nat) : CoreM Unit := do
  for i in [:n] do
    addDecl <| .defnDecl { name := .num tag i, levelParams := [], type := mkConst ``Nat, value := mkNatLit i, hints := .abbrev, safety := .safe }

run_cmd liftCoreM do
  let before ← getEnv
  addMany `Added.few 1
  unless (← checkAdded before (← getEnv)) == 1 do throwError "one"
  addMany `Added.many 5000
  unless (← checkAdded before (← getEnv)) == 5001 do throwError "many"

check_added 1 def addedOther : Nat := 0
check_added 8 mutual
  inductive AddedCtx : Type where | nil : AddedCtx | snoc (c : AddedCtx) (h : AddedOk c) : AddedCtx
  inductive AddedOk : AddedCtx → Prop where | nil : AddedOk .nil
  end

-- two environments grown apart
run_cmd liftCoreM do
  let base ← getEnv
  addMany `Added.left 100
  let left ← getEnv
  setEnv base
  addMany `Added.right 70
  let right ← getEnv
  unless (← checkAdded left right) == 70 && (← checkAdded right left) == 100 do throwError "apart"
