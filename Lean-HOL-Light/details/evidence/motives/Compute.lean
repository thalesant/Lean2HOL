import Lean
namespace Order
set_option genSizeOf false
universe u v
inductive Switch : Type (max u v) where
 | mk : List.{max u v} Switch → List.{max v u} Switch →
        List.{max u v} Switch → Switch
set_option pp.universes true in
#print Switch.rec
noncomputable def observe : Switch.{u,v} → Nat :=
  @Switch.rec.{1,u,v} (fun _ => Nat) (fun _ => Nat) (fun _ => Nat)
   (fun _ _ _ a b c => 100*a+10*b+c)
   1 (fun _ _ _ _ => 3) 2 (fun _ _ _ _ => 4)
theorem nil : observe (Switch.mk.{u,v} [] [] []) = 121 := rfl
theorem one (x : Switch.{u,v}) : observe (.mk [x] [x] [x]) = 343 := rfl
theorem same : List.{max u v} Switch.{u,v} = List.{max v u} Switch.{u,v} := rfl
end Order
