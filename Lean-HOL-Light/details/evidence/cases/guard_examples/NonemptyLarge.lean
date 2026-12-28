import Lean

-- Expected Lean rejection: specializing the original Sort-polymorphic field
-- to a proposition does not grant Nonempty a large eliminator.
noncomputable def forbidden (P : Prop) (h : Nonempty P) : Nat :=
  @Nonempty.rec P (fun _ => Nat) (fun _ => 0) h
