import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Smallest Prime Divisor p of the Sixth Fermat Number F₆ = 2⁶⁴ + 1 (p ≤ C) (`min{p prime : p | (2^64 + 1)} <= C  (500000 -> sharp 274177, Landry 1880)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ p ∣ (2 ^ 64 + 1) ∧ (p : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (274177) :=
  ⟨274177,by norm_num,by norm_num,by norm_num⟩

end SharpBounds

#print axioms SharpBounds.target_bound
