import Lean
inductive BadRose : Type where
  | node (children : List BadRose) (h : children.length = 0) : BadRose
