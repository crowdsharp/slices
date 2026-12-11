import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Exponent on log B in Baker–Wüstholz Lower Bound (log |Λ| ≥ −C₁ (log B)^C, Exact C = 1) (`w7-baker-log-b-exponent`):
    Baker–Wüstholz (1993) reduced the dependence on log B from (log B)^κ all the way to the optimal linear exponent C = 1. -/
def target_pred (C : ℝ) : Prop := (1 : ℝ) ≤ C ∧ C ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := ⟨le_rfl, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
