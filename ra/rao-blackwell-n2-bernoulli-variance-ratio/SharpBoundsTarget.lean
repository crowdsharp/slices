import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 2-Coin Bernoulli Rao–Blackwellization Variance Ratio (Var(E[X₁ | X₁ + X₂]) / Var(X₁) = 1/2) (`rao-blackwell-n2-bernoulli-variance-ratio`):
    Smallest constant C ≥ 1/2 upper-bounding Var((X₁ + X₂)/2) / Var(X₁) across all p ∈ (0, 1). -/
def RaoBlackwellN2BernoulliVarianceRatioBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ p : ℝ, 0 < p → p < 1 →
    ((1 - p) ^ 2 * (0 - p) ^ 2 + 2 * p * (1 - p) * ((1 / 2 : ℝ) - p) ^ 2 + p ^ 2 * (1 - p) ^ 2) ≤
      C * (p * (1 - p))

end SharpBounds

namespace SharpBounds
theorem target_bound : RaoBlackwellN2BernoulliVarianceRatioBound (1/2) := by
  refine ⟨by norm_num,?_⟩
  intro p _ _
  apply le_of_eq
  ring
end SharpBounds

#print axioms SharpBounds.target_bound
