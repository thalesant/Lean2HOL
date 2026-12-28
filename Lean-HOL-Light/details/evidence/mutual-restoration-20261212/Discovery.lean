/- Native discovery probes. Retain the generated public signatures,
   including multiplicity, motive order, indices and the original spines. -/
namespace Discovery
universe u
inductive Layer (α : Type u) where
  | fork : α → Layer α → Layer α
  | stop : Layer α

mutual
  inductive Left (α : Type u) where
    | left : α → Right α → Left α
  inductive Right (α : Type u) where
    | right : Left α → Right α
    | stop : Right α
end

inductive Mixed (α : Type u) where
  | node : List α → Option (Mixed α) → List (List (Mixed α)) →
      Layer (Mixed α) → Left (Mixed α) → Mixed α
#check Mixed.rec
#check Mixed.rec_1
#check Mixed.rec_2
#check Mixed.rec_3
#check Mixed.rec_4
#check Mixed.rec_5
#check Mixed.rec_6

abbrev aliasIndex (b : Bool) := b
set_option genSizeOf false in
inductive Shared (α : Type) : Bool → Type where
  | leaf : α → Shared α true
  | pair : List (Shared α true) → List (Shared α (aliasIndex true)) →
      List (Shared α true) → Shared α false

#check Shared.rec
#check Shared.rec_1
#check Shared.rec_2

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
end Discovery
