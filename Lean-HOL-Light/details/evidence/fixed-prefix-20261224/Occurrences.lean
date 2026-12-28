import Lean

open Lean

namespace PrefixAudit

-- Keep the unreduced application in the constructor type.
-- T (A : Type) has field (fun _ : Type => Nat) (T arg).
private def erased (t : Name) (arg : Expr) : Declaration :=
  let dom := mkApp (.lam `_ (.sort 1) (mkConst ``Nat) .default) (mkApp (mkConst t) arg)
  let ty := Expr.forallE `A (.sort 1)
    (.forallE `x dom (mkApp (mkConst t) (mkBVar 1)) .default) .default
  .inductDecl [] 1 [{
    name := t, type := .forallE `A (.sort 1) (.sort 1) .default,
    ctors := [{ name := t ++ `node, type := ty }]
  }] false

run_meta do
  addDecl (erased `PrefixAudit.Uniform (mkBVar 0))

#check Uniform.node

run_meta do
  addDecl (erased `PrefixAudit.Changed (mkConst ``Nat))

-- The new index binder would need the family being declared.
set_option inductive.autoPromoteIndices false in
inductive AtValue (A : Type) : A → Type where
  | mk (a : A) : AtValue A a

inductive NeedsHeader : Type where
  | node (x : NeedsHeader) : AtValue NeedsHeader x → NeedsHeader

end PrefixAudit
