import Lean
inductive NegativeArrow : Type where
  | mk : (NegativeArrow → Nat) → NegativeArrow
