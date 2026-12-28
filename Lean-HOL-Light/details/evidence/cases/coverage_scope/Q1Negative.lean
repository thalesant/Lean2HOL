import Lean
inductive HiddenTree : Type where
  | node : Nonempty HiddenTree → HiddenTree
