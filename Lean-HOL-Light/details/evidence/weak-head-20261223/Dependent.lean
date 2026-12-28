-- The second field has a type depending on the first projection.
structure Dep where
  A : Type
  x : A

noncomputable def second (z : Dep) : z.A :=
  Dep.rec (motive := fun w => w.A) (fun _ x => x) z

example (z : Dep) : second z = z.x := rfl
example (A : Type) (x : A) : second ⟨A, x⟩ = x := rfl

-- The induction step for an indexed field under two dependent inputs.
inductive Branch (P : Prop) : Nat → Prop where
  | leaf : P → Branch P 0
  | node (n : Nat) :
      ((a : Fin n) → (b : Fin (a.val + 1)) → Branch P (n + b.val)) →
      Branch P (n + 1)
#check Branch.rec
inductive Outer : Prop where
  | intro : Branch Outer 1 → Outer
#check Outer.rec

-- At n = 0 the child field has an empty first input domain.
example : Outer := .intro (.node 0 (fun a => Fin.elim0 a))
