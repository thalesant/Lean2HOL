def Dom (b : Bool) : Type := if b then Unit else Empty

inductive Fan (A : Type) : Type where
  | hold : ((b : Bool) → Dom b → A) → Fan A
inductive Tree : Type where
  | leaf : Tree
  | branch : Fan Tree → Tree
#check Tree.rec
noncomputable def heightOne : Tree → Nat :=
  Tree.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    0 (fun _ y => y + 1) (fun _ h => h true ())
theorem fromMixed (f : (b : Bool) → Dom b → Tree) :
    heightOne (.branch (.hold f)) = heightOne (f true ()) + 1 := rfl
#print axioms fromMixed

structure Dep (Z : Type 2) (A : Type) (B : A → Type) : Type where
  a : A
  v : B a
noncomputable def get {Z : Type 2} {A : Type} {B : A → Type} (x : Dep Z A B) : B x.a :=
  Dep.rec (motive := fun y => B y.a) (fun _ z => z) x
theorem get_eq {Z : Type 2} {A : Type} {B : A → Type} (x : Dep Z A B) : get x = x.v := rfl
#print axioms get_eq
