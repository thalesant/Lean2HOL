import Lean
namespace IdealAudit
inductive Secret : Prop where
  | pack (w : Nat) : Secret

-- Use the projection expression directly just as in Projection.lean.
elab "witnessOf " t:term : term => do
  let e ← Lean.Elab.Term.elabTerm t none
  return Lean.mkProj ``Secret 0 e
def reveal (x : Secret) : Nat := witnessOf x
end IdealAudit
