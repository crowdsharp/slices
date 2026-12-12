import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace SharpBounds

/-- Ceiling Galois closure is idempotent: `|((⌈((⌈x⌉ : ℤ) : ℝ)⌉ : ℤ) : ℝ) - (⌈x⌉ : ℤ)| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, |((Int.ceil ((Int.ceil x : ℤ) : ℝ) : ℤ) : ℝ) - ((Int.ceil x : ℤ) : ℝ)| ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (0) := by
  intro x
  simp

end SharpBounds

#print axioms SharpBounds.target_bound
