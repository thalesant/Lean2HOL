namespace IdealAudit
set_option genSizeOf false
-- The fixed argument of List depends on the local n.
mutual
  inductive Tree (α : Type) : Nat → Type where
    | leaf : α → Tree α 0
    | node (n : Nat) : List (Forest α n true) → Tree α (n+1)
  inductive Forest (α : Type) : Nat → Bool → Type where
    | empty : Forest α 0 false
    | cons : Tree α n → Forest α n true
end
end IdealAudit
