import Lean
inductive Contra (α : Type) : Type where
  | mk : (α → Nat) → Contra α
inductive NegativeContainer : Type where
  | mk : Contra NegativeContainer → NegativeContainer
