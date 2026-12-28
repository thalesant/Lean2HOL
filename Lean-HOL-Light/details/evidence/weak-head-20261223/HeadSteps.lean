inductive Flag : Prop where
  | yes : Flag
opaque f : Flag := .yes
def choose (P : Prop) : Prop := Flag.rec (motive := fun _ => Prop) P f
example (P : Prop) : choose P = P := rfl
inductive LoopK : Prop where
  | step : choose LoopK → LoopK
#check LoopK.rec

structure Pack where
  a : Prop
  b : Prop
opaque p : Pack := ⟨True,False⟩
def viaPack (P : Prop) := Pack.rec (motive := fun _ => Prop) (fun _ _ => P) p
example (P : Prop) : viaPack P = P := rfl
inductive LoopEta : Prop where
  | step : viaPack LoopEta → LoopEta
#check LoopEta.rec
def fieldPack (t : Pack) := Pack.rec (motive := fun _ => Prop) (fun a _ => a) t
example (q : Pack) : fieldPack q = q.a := rfl
example (q r : Prop) : fieldPack ⟨q,r⟩ = q := rfl
