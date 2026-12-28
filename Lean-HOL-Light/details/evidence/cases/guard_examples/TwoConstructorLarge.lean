import Lean

inductive TwoProofs : Prop where
  | left : TwoProofs
  | right : TwoProofs

-- Expected Lean rejection: this Prop family is not a subsingleton eliminator.
noncomputable def forbidden (h : TwoProofs) : Nat :=
  @TwoProofs.rec (fun _ => Nat) 0 1 h
