import Lean
inductive UnknownOperator (F : Type → Type) : Type where
  | mk : F (UnknownOperator F) → UnknownOperator F
