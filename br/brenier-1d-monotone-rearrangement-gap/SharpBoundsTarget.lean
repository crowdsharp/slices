import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — 2-Point Quadratic Transport Swap Penalty Coefficient (ΔCost = C · (x₂−x₁)(y₂−y₁), C = 2) (`brenier-1d-monotone-rearrangement-gap`):
    Exact factor 2 quantifying the strict cost increase whenever two transport rays cross. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x1 x2 y1 y2 : ℝ), x1 ≤ x2 → y1 ≤ y2 →
    C * ((x2 - x1) * (y2 - y1)) ≤ ((x1 - y2) ^ 2 + (x2 - y1) ^ 2) - ((x1 - y1) ^ 2 + (x2 - y2) ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro x1 x2 y1 y2 _ _
  apply le_of_eq
  ring
end SharpBounds

#print axioms SharpBounds.target_bound
