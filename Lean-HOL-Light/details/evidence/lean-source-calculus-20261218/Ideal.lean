/- Reference controls for the declarative source calculus. -/
namespace IdealAudit
universe u
example : (∀ P : Prop, P → P) := fun _ p => p
example (P : Prop) (x y : P) : x = y := rfl
example (A : Sort u) (x : A) : (let X : Sort u := A; (fun y : X => y) x) = x := rfl

set_option genSizeOf false
mutual
  inductive Tree (α : Type) : Nat → Type where
    | leaf : α → Tree α 0
    | node (n : Nat) : List (Forest α 0 true) → Tree α (n+1)
  inductive Forest (α : Type) : Nat → Bool → Type where
    | empty : Forest α 0 false
    | cons : Tree α n → Forest α n true
end
#check Tree.rec
#check Forest.rec
#check Tree.rec_1

section
variable {α : Type}
-- Each peer takes the same motives and methods, followed by its own indices.
noncomputable def trees := @Tree.rec α (fun _ _ => Nat) (fun _ _ _ => Nat)
  (fun _ => Nat) (fun _ => 1) (fun _ _ r => r + 1) 0 (fun {_} _ r => r)
  0 (fun _ _ r s => r + s)
noncomputable def forests := @Forest.rec α (fun _ _ => Nat) (fun _ _ _ => Nat)
  (fun _ => Nat) (fun _ => 1) (fun _ _ r => r + 1) 0 (fun {_} _ r => r)
  0 (fun _ _ r s => r + s)
noncomputable def lists := @Tree.rec_1 α (fun _ _ => Nat) (fun _ _ _ => Nat)
  (fun _ => Nat) (fun _ => 1) (fun _ _ r => r + 1) 0 (fun {_} _ r => r)
  0 (fun _ _ r s => r + s)

example (x : α) : trees (Tree.leaf x) = 1 := rfl
example (n : Nat) (xs : List (Forest α 0 true)) :
    trees (Tree.node n xs) = lists xs + 1 := rfl
example : forests (Forest.empty (α := α)) = 0 := rfl
example {n : Nat} (x : Tree α n) : forests (Forest.cons x) = trees x := rfl
example : lists (α := α) [] = 0 := rfl
example (h : Forest α 0 true) (t : List (Forest α 0 true)) :
    lists (h :: t) = forests h + lists t := rfl
end

inductive ProofBox (α : Type) (P : α → Prop) (x : α) : Prop where
  | mk : True → P x → ProofBox α P x
#check ProofBox.rec

set_option inductive.autoPromoteIndices false in
inductive Token : Nat → Prop where
  | mk (n : Nat) : Token n
noncomputable def value {n : Nat} (t : Token n) : Nat :=
  @Token.rec (fun _ _ => Nat) (fun k => k) n t
example (n : Nat) : value (Token.mk n) = n := rfl

example (A B : Type) (r : A → A → Prop) (f : A → B)
    (h : ∀ x y, r x y → f x = f y) (a : A) :
    Quot.lift f h (Quot.mk r a) = f a := rfl
example : Nat.gcd 30 12 = 6 := rfl
example : Nat.land 10 12 = 8 := rfl
example : Nat.lor 10 12 = 14 := rfl
example : Nat.xor 10 12 = 6 := rfl
end IdealAudit
