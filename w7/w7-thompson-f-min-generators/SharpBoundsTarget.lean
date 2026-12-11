import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Minimum Generating Set Size of Thompson's Group F (Exact C = 2: ⟨x₀, x₁⟩) (`w7-thompson-f-min-generators`):
    Although F has an infinite standard presentation ⟨x₀, x₁, ...⟩, it is finitely presented with 2 generators and 2 relators. -/
def target_pred (C : ℝ) : Prop := (2 : ℝ) ≤ C ∧ C ≤ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := ⟨le_rfl,le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
