import Init

-- A proposition-valued constructor whose field carries the recursive head.
set_option inductive.autoPromoteIndices false in
inductive Tag : Prop → Prop where
  | mk (p : Prop) : Tag p

def read (p : Prop) (t : Tag p) : Prop :=
  @Tag.rec (fun _ _ => Prop) (fun q => q) p t

inductive Chain (p : Prop) : Prop where
  | base : p → Chain p
  | step : Chain p → Chain p

inductive ViaProof (b : Prop) : Prop where
  | start : b → ViaProof b
  | next : read (Chain (ViaProof b)) (.mk (Chain (ViaProof b))) → ViaProof b
#check ViaProof.rec
theorem viaProof (b : Prop) : ViaProof b ↔ b := by
  refine ⟨?_, ViaProof.start⟩
  exact @ViaProof.rec b (fun _ => b) (fun _ => b)
    (fun h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
#print axioms viaProof

-- Specialize a dependent telescope. The argument preceding the nested
-- predicate determines the domain of one of its inputs.
inductive Earlier (A : Type) (B : A → Type) (p : Prop) : A → Prop where
  | base (a : A) : p → Earlier A B p a
  | step (a : A) (f : B a → A) :
      ((u : B a) → Earlier A B p (f u)) → Earlier A B p a

inductive Later (A : Type) (B : A → Type) : Prop where
  | intro (a : A) : Earlier A B (Later A B) a → Later A B
#check Later.rec

-- The B a inputs are all available on the left. On the right none exist.
theorem allInputs (A : Type) (B : A → Type) (full : ∀ a, B a) : ¬ Later A B :=
  @Later.rec A B (fun _ => False) (fun _ _ => False)
    (fun _ _ h => h) (fun _ _ h => h) (fun a _ _ h => h (full a))

theorem noInputs : Later Unit (fun _ => Empty) :=
  .intro () (.step () (fun _ => ()) (fun u => Empty.elim u))
#print axioms allInputs
#print axioms noInputs
