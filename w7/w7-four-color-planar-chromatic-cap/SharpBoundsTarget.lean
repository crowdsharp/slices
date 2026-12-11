import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Maximum Chromatic Number Over All Simple Planar Graphs (Four Color Theorem, C = 4) (`w7-four-color-planar-chromatic-cap`):
    Four Color Theorem establishes χ(G) ≤ 4 for every planar graph, tight at K₄. -/
def target_pred (C : ℝ) : Prop := (4 : ℝ) ≤ C ∧ C ≤ 4

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4) := ⟨le_rfl, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
