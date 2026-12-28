abbrev aliasIndex (b : Bool) := b
set_option genSizeOf false in
inductive Shared (α : Type) : Bool → Type where
  | leaf : α → Shared α true
  | pair : List (Shared α true) → List (Shared α (aliasIndex true)) →
      List (Shared α true) → Shared α false

example (α : Type) : List (Shared α true) = List (Shared α (aliasIndex true)) := rfl

noncomputable def read {α : Type} : {i : Bool} → Shared α i → Nat :=
  @Shared.rec α (fun _ _ => Nat) (fun _ => Nat) (fun _ => Nat)
    (fun _ => 0) (fun _ _ _ a b c => 100*a + 10*b + c)
    1 (fun _ _ _ _ => 3) 2 (fun _ _ _ _ => 4)

theorem separate {α : Type} : read (Shared.pair (α := α) [] [] []) = 121 := rfl
theorem separate_cons {α : Type} (h : Shared α true) (t : List (Shared α true)) :
    read (Shared.pair (h :: t) (h :: t) (h :: t)) = 343 := rfl

#print axioms separate
#print axioms separate_cons
