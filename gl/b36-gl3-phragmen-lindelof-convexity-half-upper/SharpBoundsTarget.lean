import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Self-Dual GL₃ Phragmén–Lindelöf Critical-Line Convexity Baseline μ₃(1/2) ≤ C (`sup_{sigma in [1/2, 1]} 3 * (1 - sigma) / 2 <= C  (convexity barrier 3/4 = 0.75)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ σ : ℝ, (1 : ℝ) / 2 ≤ σ ∧ σ ≤ 1 → (3 : ℝ) * (1 - σ) / 2 ≤ C

theorem target_bound : target_pred (3 / 4) := by
  intro σ h
  linarith only [h.1]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
