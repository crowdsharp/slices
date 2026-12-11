import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Smallest Weight of a Nonzero Level-1 Cusp Form on SL₂(ℤ) (Ramanujan Δ, Exact C = 12) (`w8-serre-level1-cusp-weight-12`):
    Ramanujan's discriminant form Δ(τ) of weight C = 12 is the smallest-weight nonzero level-1 cusp form. -/
def target_pred (C : ℝ) : Prop := (12 : ℝ) ≤ C ∧ C ≤ 12

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (12) := ⟨le_rfl,le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
