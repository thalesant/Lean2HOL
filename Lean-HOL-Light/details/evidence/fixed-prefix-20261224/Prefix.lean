import Lean

open Lean

namespace PrefixAudit

-- All three parameters disappear from the specialized constructor
-- once its result is replaced by the private family at index zero.
inductive Slot (A : Type) (a : A) (X : Type) : Nat → Type where
  | mk : Slot A a X 0

-- T (n : Nat) has constructor
--   node (n : Nat) (k : Nat) : Slot Nat a (T n) k → T n
-- In the field type, #1 is the shared n and #0 is the local k.
private def block (t : Name) (a : Expr) : Declaration :=
  let tn := mkApp (mkConst t) (mkBVar 1)
  let field := mkApp4 (mkConst ``Slot) (mkConst ``Nat) a tn (mkBVar 0)
  let bindNat := fun (x : Name) (b : Expr) =>
    Expr.forallE x (mkConst ``Nat) b .default
  let ty := bindNat `n (bindNat `k (.forallE `z field (tn.liftLooseBVars 0 1) .default))
  .inductDecl [] 1 [{
    name := t, type := bindNat `n (.sort 1),
    ctors := [{ name := t ++ `node, type := ty }]
  }] false

-- Submit the expressions to the kernel without elaborating the field.
run_meta do
  addDecl (block `PrefixAudit.Good (mkBVar 1))

#check Good.rec

run_meta do
  addDecl (block `PrefixAudit.Wrong (mkConst ``Bool.false))

run_meta do
  addDecl (block `PrefixAudit.Local (mkBVar 0))

end PrefixAudit
