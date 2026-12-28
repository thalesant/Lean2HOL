/- Run with lean +leanprover/lean4:v4.36.0 scripts/kernel-comparison.lean.
   The axiom here is a negative control local to this Lean file.
   It is not an assumption of the HOL interpretation. -/
import Lean
open Lean

theorem thA : True ∧ True := ⟨trivial, trivial⟩
axiom axA : True ∧ True

def pick (h : True ∧ True) (P : Prop) : Prop :=
  And.rec (motive := fun _ => Prop) (fun _ _ => P) h

inductive Q : Prop | mk : pick thA Q → Q
#check Q.rec

/-- error: (kernel) arg #1 of 'Qax.mk' contains a non valid occurrence of the datatypes being declared -/
#guard_msgs in
inductive Qax : Prop | mk : pick axA Qax → Qax

def Fam := Nat → Type
run_meta do
  addDecl (.inductDecl [] 0 [{name := `TestFam, type := mkConst ``Fam, ctors := [{name := `TestFam.z, type := mkApp (mkConst `TestFam) (mkConst ``Nat.zero)}]}] false)
#check TestFam
#check TestFam.rec

run_meta do
  let u := Level.param `u
  let v := Level.param `v
  let a := Level.imax u v
  let b := Level.imax a v
  for (s,t,expected) in [(a,a,true),(a,b,false),(b,a,false)] do
    match Kernel.isDefEq (← getEnv) {} (.sort s) (.sort t) with
    | .ok yes =>
      unless yes == expected do throwError "level comparison changed"
      logInfo m!"Sort {s} =?= Sort {t}: {yes}"
    | .error _ => throwError "kernel error"

def erase (_ : Type) := Nat
inductive HiddenRecProbe : Type where | mk : erase HiddenRecProbe → HiddenRecProbe
run_meta do
  let .inductInfo info ← getConstInfo ``HiddenRecProbe | throwError "not an inductive"
  unless info.isRec do throwError "recursive flag changed"
  logInfo m!"HiddenRecProbe.isRec = {info.isRec}"
#check HiddenRecProbe.rec
run_meta do
  let a := mkConst ``HiddenRecProbe
  let f := Expr.lam `x a (mkApp (mkConst ``HiddenRecProbe.mk) (.proj ``HiddenRecProbe 0 (.bvar 0))) .default
  let g := Expr.lam `x a (.bvar 0) .default
  match Kernel.isDefEq (← getEnv) {} f g with
  | .ok yes =>
    if yes then throwError "unexpected eta"
    logInfo m!"rebuild equals identity? {yes}"
  | .error _ => throwError "kernel error"

inductive PlainRecProbe : Type where | mk : Nat → PlainRecProbe
run_meta do
  let .inductInfo info ← getConstInfo ``PlainRecProbe | throwError "not an inductive"
  if info.isRec then throwError "plain flag changed"
  logInfo m!"PlainRecProbe.isRec = {info.isRec}"
  let a := mkConst ``PlainRecProbe
  let f := Expr.lam `x a (mkApp (mkConst ``PlainRecProbe.mk) (.proj ``PlainRecProbe 0 (.bvar 0))) .default
  let g := Expr.lam `x a (.bvar 0) .default
  match Kernel.isDefEq (← getEnv) {} f g with
  | .ok yes =>
    unless yes do throwError "missing eta"
    logInfo m!"plain rebuild equals identity? {yes}"
  | .error _ => throwError "kernel error"
run_meta do
  for h in [``thA, ``axA] do
    match Kernel.whnf (← getEnv) {} (mkApp2 (mkConst ``pick) (mkConst h) (mkConst ``True)) with
    | .ok e =>
      unless (e == mkConst ``True) == (h == ``thA) do throwError "head reduction changed"
      logInfo m!"whnf pick {h} True: {e}"
    | .error _ => throwError "kernel whnf error"
#check Char.ofNat
#check String.ofList
