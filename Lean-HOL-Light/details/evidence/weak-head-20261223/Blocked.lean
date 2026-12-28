set_option inductive.autoPromoteIndices false in
inductive Tag : Prop → Prop where
  | mk (P : Prop) : Tag P
opaque wrap (P : Prop) : Tag P := .mk P
def untag (P : Prop) (t : Tag P) : Prop :=
   @Tag.rec (fun _ _ => Prop) (fun A => A) P t
example (P : Prop) : untag P (wrap P) = untag P (.mk P) := rfl
example (P : Prop) : untag P (.mk P) = P := rfl
#check Tag.rec
inductive LoopTag : Prop where
  | step : untag LoopTag (wrap LoopTag) → LoopTag
