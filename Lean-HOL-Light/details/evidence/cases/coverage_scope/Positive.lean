import Lean

namespace CoverageScope

inductive ONat : Type where
  | mk : Option ONat → ONat

inductive DoubleRose : Type where
  | node : List (List DoubleRose) → DoubleRose

mutual
  inductive Tree (α : Type) : Type where
    | node : α → Forest α → Tree α
  inductive Forest (α : Type) : Type where
    | nil : Forest α
    | cons : Tree α → Forest α → Forest α
end

mutual
  inductive At (α : Type) : Nat → Type where
    | base : α → At α 0
    | step : Edge α n true → At α (n + 1)
  inductive Edge (α : Type) : Nat → Bool → Type where
    | back : At α n → Edge α n true
end

set_option inductive.autoPromoteIndices false in
inductive Token : Nat → Prop where
  | mk (n : Nat) : Token n

noncomputable def tokenValue {n : Nat} (h : Token n) : Nat :=
  @Token.rec (fun _ _ => Nat) (fun k => k) n h
example (n : Nat) : tokenValue (Token.mk n) = n := rfl

inductive GoodRose : Type where
  | node (children : List GoodRose) (label : Nat) : GoodRose

inductive OrdinaryBox : Type where
  | mk : Nonempty Nat → OrdinaryBox

#check ONat.rec
#check DoubleRose.rec
#check Tree.rec
#check Forest.rec
#check At.rec
#check Edge.rec
#check Token.rec
#check GoodRose.rec
#check OrdinaryBox.rec
end CoverageScope
