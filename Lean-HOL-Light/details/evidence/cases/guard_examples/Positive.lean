import Lean

/- Reference acceptance controls for the T99 documentation.
   These are Lean tests, not HOL admission proofs. Local guard outcomes are
   documented separately in docs/evidence/source-guard-catalogue-20261211. -/
namespace GuardExamples

universe u

inductive Single (P : Prop) : Prop where
  | mk : P → Single P

noncomputable def singleValue {P : Prop} (h : Single P) : Nat :=
  @Single.rec P (fun _ => Nat) (fun _ => 0) h

example {P : Prop} (h : P) : singleValue (Single.mk h) = 0 := rfl

inductive EqLike (α : Sort u) (a : α) : α → Prop where
  | refl : EqLike α a a

noncomputable def eqValue {α : Sort u} {a b : α} (h : EqLike α a b) : Nat :=
  @EqLike.rec α a (fun _ _ => Nat) 0 b h

example {α : Sort u} (a : α) : eqValue (@EqLike.refl α a) = 0 := rfl

-- Lean accepts this large eliminator; local SE1-P excludes its True field.
inductive UnitProof : Prop where
  | mk : True → UnitProof

noncomputable def unitProofValue (h : UnitProof) : Nat :=
  @UnitProof.rec (fun _ => Nat) (fun _ => 0) h

example (h : True) : unitProofValue (UnitProof.mk h) = 0 := rfl

-- Lean also accepts a proof field whose type is an application.
inductive AppliedProof (α : Type) (P : α → Prop) (a : α) : Prop where
  | mk : P a → AppliedProof α P a

noncomputable def appliedValue {α : Type} {P : α → Prop} {a : α}
    (h : AppliedProof α P a) : Nat :=
  @AppliedProof.rec α P a (fun _ => Nat) (fun _ => 0) h

example {α : Type} {P : α → Prop} {a : α} (h : P a) :
    appliedValue (AppliedProof.mk h) = 0 := rfl

mutual
  inductive Expr : Type where
    | atom : Expr
    | bind : Decl → Expr
  inductive Decl : Type where
    | value : Expr → Decl
end

inductive Branch : Type where
  | leaf : Branch
  | node : (Nat → Branch) → Branch

inductive FunctionalRose : Type where
  | node : (Nat → List FunctionalRose) → FunctionalRose

-- Positive in Lean's general grammar; excluded by local NC1.
inductive FunctionList : Type where
  | node : List (Nat → FunctionList) → FunctionList

#check Single.rec
#check EqLike.rec
#check UnitProof.rec
#check AppliedProof.rec
#check Expr.rec
#check Decl.rec
#check Branch.rec
#check FunctionalRose.rec
#check FunctionList.rec

end GuardExamples
