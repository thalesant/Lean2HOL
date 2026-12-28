import Lean

namespace IdealAudit
set_option inductive.autoPromoteIndices false in
inductive Indexed : Nat → Type where
  | mk (n : Nat) (b : Bool) : Indexed n

-- Construct the kernel expression directly, bypassing field notation.
elab "secondField " t:term : term => do
  let e ← Lean.Elab.Term.elabTerm t none
  return Lean.mkProj ``Indexed 1 e
def get {n : Nat} (x : Indexed n) : Bool := secondField x
example (n : Nat) (b : Bool) : get (Indexed.mk n b) = b := rfl

example (n : Nat) : Nat.sub n 0 = n := rfl
example (n m : Nat) : Nat.mul n (Nat.succ m) = Nat.add (Nat.mul n m) n := rfl
example : "λ" = String.ofList [Char.ofNat 955] := rfl
#print get
end IdealAudit
