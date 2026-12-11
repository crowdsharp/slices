import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Minimum Order of an Imperfect Odd Hole in a Non-Perfect Graph (C = 5) (`w7-spgt-min-odd-hole-order`):
    Every odd cycle of length 3 is a clique (perfect); the smallest imperfect odd hole is C₅. -/
def target_pred (C : ℝ) : Prop := (5 : ℝ) ≤ C ∧ C ≤ 5

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5) := ⟨le_rfl, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
