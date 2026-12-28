/- Kernel comparisons A, B and C. Run locally with
   lean +leanprover/lean4:v4.36.0 scripts/kernel-comparison-abc.lean

   The outer file imports Lean for its API. The experiment in A uses a
   separate, empty, trust-level-zero environment with kernel checking on.
   No declaration is added to Init or imported into the project. -/
import Lean
open Lean

namespace Comparison

private def checked (e : Environment) (d : Declaration) : IO Environment := do
  match e.addDeclCore 10000000 5000 d none true with
  | .ok e => IO.println s!"  checked {d.getNames}"; return e
  | .error ex => throw (IO.userError (← (ex.toMessageData {}).toString))

private def piE (t body : Expr) := mkForall `x .default t body
private def lamE (t body : Expr) := mkLambda `x .default t body
private def defE (nm : Name) (t v : Expr) : Declaration := .defnDecl
  { name := nm, type := t, value := v, levelParams := [], hints := .regular 1, safety := .safe }

-- The two runs differ only in the name of the first projection.
private def arithmetic (op : Name) (accelerated : Bool) : IO Unit := do
  IO.println s!"A, first projection named {op}"
  let n := mkConst `Nat
  let z := mkConst `Nat.zero
  let s := mkConst `Nat.succ
  let a := mkConst op
  let e ← checked (← mkEmptyEnvironment 0) (.inductDecl [] 0
    [{name := `Nat, type := mkSort .one, ctors :=
        [{name := `Nat.zero, type := n}, {name := `Nat.succ, type := piE n n}]}] false)
  let e ← checked e (defE op (piE n (piE n n)) (lamE n (lamE n (mkBVar 1))))
  let one := mkApp s z
  let ex := mkApp2 a z one
  match Kernel.whnf e {} ex with
  | .ok wh =>
    IO.println s!"  {ex} ↦ {wh}"
    unless wh == (if accelerated then mkRawNatLit 1 else z) do
      throw (IO.userError "unexpected reduction")
  | .error _ => throw (IO.userError "reduction failed")
  -- D 0 = (∀ P : Prop, P → P), D (succ _) = (∀ P : Prop, P)
  let zprop := piE (mkSort .zero) (piE (mkBVar 0) (mkBVar 1))
  let oprop := piE (mkSort .zero) (mkBVar 0)
  let d := mkApp3 (mkConst `Nat.rec [.one]) (lamE n (mkSort .zero))
    zprop (lamE n (lamE (mkSort .zero) oprop))
  -- openCase : ∀ y : Nat, D (op 0 y)
  let e ← checked e (defE `openCase (piE n (mkApp d (mkApp2 a z (mkBVar 0))))
    (lamE n (lamE (mkSort .zero) (lamE (mkBVar 0) (mkBVar 0)))))
  let thm := Declaration.thmDecl {name := `closedCase, levelParams := [], type := oprop,
                                  value := mkApp (mkConst `openCase) one}
  match e.addDeclCore 10000000 5000 thm none true with
  | .ok _ =>
    unless accelerated do throw (IO.userError "control was accepted")
    IO.println "  kernel accepted closedCase of type (∀ P : Prop, P)"
  | .error ex =>
    if accelerated then throw (IO.userError (← (ex.toMessageData {}).toString))
    IO.println "  kernel rejected closedCase for the unrecognized name"

#eval arithmetic `Nat.add true
#eval arithmetic `Other.add false

-- B, the major is a parameter. The copy of Box in Tree has a recursive field.
structure Box (a : Type) where val : a
inductive Tree | leaf | node : Box Tree → Tree

def testB (b : Box Tree) (P : Type) : Type :=
  Tree.rec_1.{2} (motive_1 := fun _ => Type) (motive_2 := fun _ => Type)
    Nat (fun _ _ => Nat) (fun _ _ => P) b
-- Suppress an unrelated failure of automatic SizeOf instance generation.
set_option genSizeOf false in
inductive Later (b : Box Tree) : Type
  | base : Later b
  | recB : testB b (Later b) → Later b
#print Later.rec

-- C, the written level u is symbolic. Specializing after admission is legal.
inductive T.{u} (z : PUnit.{u}) : Type
  | leaf : T z
  | mk : PUnit.rec.{2,u} (motive := fun _ => Type) (T z) z → T z
#print T.rec

set_option pp.universes true in
#check @T.{0}
-- Resubmitting the same shape with zero in place of u fails.
/-- error: (kernel) arg #2 of 'Comparison.T0.mk' contains a non valid occurrence of the datatypes being declared -/
#guard_msgs in
inductive T0 (z : PUnit.{0}) : Type
  | leaf : T0 z
  | mk : PUnit.rec.{2,0} (motive := fun _ => Type) (T0 z) z → T0 z
end Comparison
