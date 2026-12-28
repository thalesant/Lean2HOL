import Lean

/- Compare public position counts with the actual declaration table.
   The expected names are explicit, including siblings and empty families. -/
open Lean
namespace Frontier
set_option genSizeOf false

inductive Wrapper (α : Type) where
 | empty
 | node : Option α → List (Wrapper α) → Wrapper α

mutual
 inductive Left (α : Type) where
   | item : α → Right α → Left α
 inductive Right (α : Type) where
   | finish
   | turn : Left α → Right α
end

inductive VoidFamily (α : Type) where

inductive Composite where
 | make : List Nat → Wrapper Composite → (Nat → Right Composite) →
          VoidFamily Composite → Composite

inductive Deep where
 | pack : List (List (Option (List Deep))) → Deep

abbrev aliasIndex (b : Bool) := b
inductive Shared : Bool → Type where
 | branch : List (Shared true) → List (Shared (aliasIndex true)) →
           List (Shared true) → Shared false

mutual
 inductive Tree where
   | node : List Forest → Tree
 inductive Forest where
   | tree : Tree → Forest
end

def checkTable (name : Name) (expected : List Name) : CoreM Unit := do
 let .inductInfo root ← getConstInfo name | throwError "missing inductive"
 unless root.numTypeFormers == expected.length do
    throwError "{name} has {root.numTypeFormers} positions, expected {expected.length}"
 IO.println s!"{name} originals={root.all.length} auxiliary={root.numNested} positions={root.numTypeFormers}"
 for r in expected do
   let .recInfo entry ← getConstInfo r | throwError "missing recursor {r}"
   unless entry.numMotives == expected.length do
     throwError "wrong motive count for {r}"
   IO.println s!"  {r} motives={entry.numMotives} methods={entry.numMinors} rules={entry.rules.length}"

#eval checkTable ``Wrapper [``Wrapper.rec, ``Wrapper.rec_1]
#eval checkTable ``Composite [``Composite.rec, ``Composite.rec_1, ``Composite.rec_2,
  ``Composite.rec_3, ``Composite.rec_4, ``Composite.rec_5, ``Composite.rec_6]
#eval checkTable ``Deep [``Deep.rec, ``Deep.rec_1, ``Deep.rec_2, ``Deep.rec_3, ``Deep.rec_4]
#eval checkTable ``Shared [``Shared.rec, ``Shared.rec_1, ``Shared.rec_2]
#eval checkTable ``Tree [``Tree.rec, ``Forest.rec, ``Tree.rec_1]
#check Composite.rec
#check Shared.rec
#check Tree.rec
end Frontier
