-- Two mutual groups. The second is nested through the first.
inductive Wrap (F : Prop → Prop) (P : Prop) : Prop where
  | mk : F P → Wrap F P

axiom U : Prop
mutual
  inductive A (P : Prop) : Prop where
    | base : P → A P
    | fromE : E P → A P
  inductive E (P : Prop) : Prop where
    | fromA : U → A P → E P
end

mutual
  inductive C (P : Prop) : Prop where
    | viaA : A (D P) → C P
  inductive D (P : Prop) : Prop where
    | base : P → D P
    | viaC : C P → D P
    | viaE : E (D P) → D P
end

inductive T (B : Prop) : Prop where
  | start : B → T B
  | viaC : C (T B) → T B
  | viaA : A (D (T B)) → T B
  | viaWrap : Wrap E (D (T B)) → T B

#check T.rec

-- Every motive has value B. Each noninitial rule passes on its child answer.
theorem generated (B : Prop) : T B ↔ B := by
  refine ⟨?_, T.start⟩
  exact @T.rec B
    (fun _ => B) (fun _ => B) (fun _ => B)
    (fun _ => B) (fun _ => B) (fun _ => B)
    (fun b => b) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun _ h => h) (fun _ h => h) (fun _ _ h => h) (fun _ h => h)

#print axioms generated
