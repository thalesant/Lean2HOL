/- A conservative inventory of stored Init inductive declarations.
   lean +leanprover/lean4:v4.36.0 --run scripts/kernel-survey.lean
   This tests syntactic sufficient conditions, not global source admission. -/
import Lean
open Lean

def containsBlock (ns : List Name) (t : Expr) : Bool :=
  (t.find? fun e => e.isConst && ns.contains e.constName!).isSome

-- The compact tuple drops exactly the preceding direct recursive fields.
def avoids (positions : List Nat) (t : Expr) : Bool :=
  positions.all fun k => !t.hasLooseBVar k

def endpoint (i : InductiveVal) (prior : Nat) (removed : List Nat) (t : Expr) : Bool :=
  let args := t.getAppArgs
  t.getAppFn == mkConst i.name (i.levelParams.map mkLevelParam) &&
    args.size == i.numParams + i.numIndices &&
    (List.range i.numParams).all (fun j => args[j]! == mkBVar (prior + i.numParams - 1 - j)) &&
    args.all (fun e => !containsBlock i.all e && avoids removed e)

def child (i : InductiveVal) (n : Nat) (removed : List Nat) (t : Expr) : Bool :=
  match t with
  | .forallE _ a b _ =>
    !containsBlock i.all a && avoids removed a && child i (n+1) (removed.map Nat.succ) b
  | _ => endpoint i n removed t

def direct (piFields : Bool) (i : InductiveVal) (n : Nat) (removed : List Nat) (t : Expr) : Bool :=
  match t with
  | .forallE _ a b _ =>
    let recField := containsBlock i.all a
    (if recField then (if piFields then child else endpoint) i n removed a else avoids removed a) &&
      direct piFields i (n+1) ((if recField then [0] else []) ++ removed.map Nat.succ) b
  | _ => endpoint i n removed t

def inspectCtor (piFields : Bool) (i : InductiveVal) (n : Nat) (t : Expr) : Bool :=
  match n, t with
  | 0, _ => direct piFields i 0 [] t
  | n+1, .forallE _ a b _ => !containsBlock i.all a && inspectCtor piFields i n b
  | _, _ => false

def pureSpine (nm : Name) (t : Expr) : Bool :=
  match t with
  | .forallE _ a b _ => a == mkConst nm && pureSpine nm b
  | _ => t == mkConst nm

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `Init}] {}
  let mut count := 0
  let mut single := 0
  let mut directCount := 0
  let mut recursiveCount := 0
  let mut pureCases := #[]
  let mut excluded := #[]
  let mut indirect := #[]
  let mut functions := #[]
  for (_, c) in e.constants.toList do
    let .inductInfo i := c | continue
    count := count+1
    if i.isUnsafe || i.numNested != 0 || i.all != [i.name] then
      excluded := excluded.push i.name.toString
      continue
    single := single+1
    let mut types := #[]
    for name in i.ctors do
      let some (.ctorInfo ctor) := e.find? name | throw (IO.userError s!"missing {name}")
      types := types.push ctor.type
    if containsBlock i.all i.type || !types.all (inspectCtor true i i.numParams) then
      indirect := indirect.push i.name.toString
      continue
    if !types.all (inspectCtor false i i.numParams) then
      functions := functions.push i.name.toString
      continue
    directCount := directCount+1
    if i.isRec then recursiveCount := recursiveCount+1
    if i.type.isSort && i.levelParams.isEmpty && types.all (pureSpine i.name) then
      pureCases := pureCases.push i.name.toString
  IO.println s!"Init inductive constants {count}, safe single non-nested {single}"
  IO.println s!"direct compact shape {directCount}, of which flagged recursive {recursiveCount}"
  IO.println s!"excluded {excluded.qsort (· < ·)}, outside shape {indirect.qsort (· < ·)}"
  IO.println s!"additional with function fields {functions.qsort (· < ·)}"
  IO.println s!"closed self-only {pureCases.size}: {pureCases.qsort (· < ·)}"
