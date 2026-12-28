inductive Loop : Prop where
 | roll : Loop → Loop
#check Loop.rec
noncomputable def omega (h : Loop) : Nat :=
  Loop.rec (motive := fun _ => Nat) (fun _ r => Nat.succ r) h

theorem viaFin (h : Loop) : False :=
  let a : Fin (Nat.succ (omega h)) := Fin.last (omega h)
  let b : Fin (omega (.roll h)) := a
  let c : Fin (omega h) := b
  Nat.lt_irrefl (omega h) c.isLt
#print viaFin
#print axioms viaFin
theorem noLoop : ¬ Loop :=
  Loop.rec (motive := fun _ => False) (fun _ ih => ih)
#print axioms noLoop

noncomputable def fixAt {A : Type} (h : Loop) (f : A → A) : A :=
  Loop.rec (motive := fun _ => A) (fun _ x => f x) h

theorem unfolds {A : Type} (h : Loop) (f : A → A) : fixAt h f = f (fixAt h f) :=
  calc
    fixAt h f = fixAt (.roll h) f := rfl
    _ = f (fixAt h f) := rfl
#print axioms unfolds

namespace Growth
-- A type-level fixed point. All conversions are separated by typed lets.
noncomputable def R (h : Loop) : Type :=
  Loop.rec (motive := fun _ => Type) (fun _ r => r → Nat) h

noncomputable def grow (h : Loop) : Nat :=
  let d : R h → Nat := fun x =>
    let y : R (.roll h) := x
    let f : R h → Nat := y
    Nat.succ (f x)
  let a : R (.roll h) := d
  let b : R h := a
  d b

#print grow
#print axioms grow
end Growth

def R (_ _ : Nat) : Prop := True
noncomputable def w (h : Acc R 0) : Nat :=
  Acc.rec (motive := fun _ _ => Nat)
    (fun x _ ih => Nat.succ (ih x True.intro)) h

theorem accFin (h : Acc R 0) : False :=
  let a : Fin (Nat.succ (w h)) := Fin.last (w h)
  let y : Fin (Nat.succ (w (Acc.inv h True.intro))) := a
  let b : Fin (w (Acc.intro 0 (fun _ r => Acc.inv h r))) := y
  let c : Fin (w h) := b
  Nat.lt_irrefl (w h) c.isLt

theorem noAcc (h : Acc R 0) : False :=
  Acc.rec (motive := fun _ _ => False)
    (fun x _ ih => ih x True.intro) h
#print axioms accFin
#print axioms noAcc
