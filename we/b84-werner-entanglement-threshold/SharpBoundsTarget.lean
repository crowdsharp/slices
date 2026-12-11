import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Peres–Horodecki partial-transpose zero crossing for 2-qubit Werner state: `(1 - 3*p)/4 = 0 → p = 1/3 ≤ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℝ, (1 - 3 * p) / 4 = 0 → p ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1/3) := by
  intro p hp
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
