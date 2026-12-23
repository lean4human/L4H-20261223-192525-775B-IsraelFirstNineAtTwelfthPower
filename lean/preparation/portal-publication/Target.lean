import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Digits.Defs

open scoped Classical

noncomputable def israelNineTime (n : ℕ) : ℤ :=
  if h : ∃ k : ℕ, 1 ≤ k ∧ 9 ∈ Nat.digits 10 (n ^ k) then
    (Nat.find h : ℤ)
  else -1

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n → (israelNineTime n = 12 ↔ ∃ j : ℕ, n = 2 * 10 ^ j)
