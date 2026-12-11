module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

public section

namespace SharpBounds

/-- Amicable Pair Abundancy Product Lower Bound (σ(m)/m)·(σ(n)/n) > C for Every Amicable Pair m < n (`(sigma(m)/m) * (sigma(n)/n) > C  for every amicable pair 1 <= m < n  (sharp C = 4)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (m n : ℕ), 1 ≤ m → m < n → ArithmeticFunction.sigma 1 m = m + n → ArithmeticFunction.sigma 1 n = m + n → C < ((ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ)) * ((ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ))

theorem target_bound : target_pred (4/1) := by
  intro m n hm hmn h₁ h₂
  have a : 0 < (m : ℝ) := by exact_mod_cast hm
  have b : (m : ℝ) < n := by exact_mod_cast hmn
  rw [h₁, h₂, Nat.cast_add, div_mul_div_comm, div_one, lt_div_iff₀ (mul_pos a (a.trans b))]
  nlinarith only [sq_pos_of_pos (sub_pos.mpr b)]

end SharpBounds

#print axioms SharpBounds.target_bound
