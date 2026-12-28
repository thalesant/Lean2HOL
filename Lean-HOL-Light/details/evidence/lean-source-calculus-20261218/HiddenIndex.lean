namespace IdealAudit
set_option inductive.autoPromoteIndices false in
inductive Hidden : Nat → Prop where
  | mk (n : Nat) : Hidden (n+1)
#check Hidden.rec
-- Expected rejection. The entire index is n+1, not the field n.
noncomputable def extract {i : Nat} (h : Hidden i) : Nat :=
  @Hidden.rec (fun _ _ => Nat) (fun n => n) i h
end IdealAudit
