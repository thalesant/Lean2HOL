-- Source-level typings used in the two separation counterexamples.
-- The semantic identifications are established in the paper.
namespace Review

inductive VoidP : Prop
def T0 := VoidP → VoidP
def T1 := VoidP → Nat
def T2 := VoidP → Type
example : Prop := T0
example : Sort 1 := T1
example : Sort 2 := T2
example : Sort 1 := T1 → Nat
example : Sort 2 := T2 → Nat
def one : Nat → Sort 1 := fun _ => T1
def two : Nat → Sort 2 := fun _ => T2

inductive BigIndex : Sort 2 → Sort 1 where
  | put : (Nat → Bool) → BigIndex (Sort 1)
#check BigIndex.rec

theorem zeroPlus : ∀ n : Nat, Nat.add 0 n = n :=
  Nat.rec (motive := fun n => Nat.add 0 n = n)
    (Eq.refl 0) (fun _ h => congrArg Nat.succ h)
#print axioms zeroPlus

inductive Tree where
  | leaf
  | node : List Tree → Tree

inductive Iter where
  | leaf
  | node : List (List Iter) → Iter
#check Iter.rec

end Review
