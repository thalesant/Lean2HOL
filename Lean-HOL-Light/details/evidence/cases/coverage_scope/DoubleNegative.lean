import Lean
inductive DoubleNegative : Type where
  | mk : ((DoubleNegative → Nat) → Nat) → DoubleNegative
