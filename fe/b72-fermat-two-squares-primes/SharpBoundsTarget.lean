import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Real.Basic

namespace SharpBounds

/-- Fermat's two-square theorem verified for all primes `p ≤ C` with `p ≡ 1 (mod 4)` (`C = 50`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, (p : ℝ) ≤ C → Nat.Prime p → p % 4 = 1 → ∃ a b : ℕ, a ^ 2 + b ^ 2 = p

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (50 : ℝ) := by
  intro p _ hp hmod
  letI : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)
end SharpBounds

#print axioms SharpBounds.target_bound
