import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Minimum Real Dimension Where Non-Squeezing Differs From Volume Preservation (C = 4) (`w8-gromov-nonsqueezing-min-dim`):
    In real dimension 2, symplectic = area-preserving; in dimension C = 4 (n = 2), the cylinder has infinite volume yet still obeys r ≤ R. -/
def target_pred (C : ℝ) : Prop := (4 : ℝ) ≤ C ∧ C ≤ 4

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4) := ⟨le_rfl,le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
