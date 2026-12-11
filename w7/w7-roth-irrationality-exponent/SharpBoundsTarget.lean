import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Irrationality Exponent μ(α) of Every Algebraic Irrational (Roth's Theorem, Exact C = 2) (`w7-roth-irrationality-exponent`):
    Roth (1955) proved μ(α) ≤ 2 for all algebraic irrationals, matching Dirichlet's universal lower bound μ(α) ≥ 2. -/
def target_pred (C : ℝ) : Prop := (2 : ℝ) ≤ C ∧ C ≤ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := ⟨le_rfl, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
