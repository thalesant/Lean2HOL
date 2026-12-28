inductive Wrap (F : Prop → Prop) (P : Prop) : Prop where
  | mk : F P → Wrap F P
inductive WrapVac (F : Prop → Empty → Prop) (P : Prop) : Prop where
  | mk (i : Empty) : F P i → WrapVac F P
mutual
  inductive Live (P : Prop) : Prop where
    | base : P → Live P
    | via (i : Empty) : Vac P i → Live P
  inductive Vac (P : Prop) : Empty → Prop where
    | back (i : Empty) : Live P → Vac P i
end
mutual
  inductive C (P : Prop) : Prop where
    | step : Live (D P) → C P
  inductive D (P : Prop) : Prop where
    | start : P → D P
    | loop : C P → D P
end
inductive T (B : Prop) : Prop where
  | base : B → T B
  | viaC : C (T B) → T B
  | direct : Live (D (T B)) → T B
  | indirect : Wrap Live (D (T B)) → T B
  | viaVac : WrapVac Vac (D (T B)) → T B
#check T.rec
theorem generated (B : Prop) : T B ↔ B := by
  refine ⟨?_, T.base⟩
  exact @T.rec B
    (fun _ => B) (fun _ => B) (fun _ => B)
    (fun _ => B) (fun _ _ => B) (fun _ => B) (fun _ => B)
    (fun b => b) (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ h => h) (fun _ _ h => h)
#print axioms generated
