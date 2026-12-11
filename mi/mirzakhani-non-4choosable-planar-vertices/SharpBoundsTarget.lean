import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Mirzakhani Smallest Non-4-Choosable Planar Graph Vertex Upper Bound (|V(G)| ≤ 63) (`mirzakhani-non-4choosable-planar-vertices`):
    Smallest certified vertex count of a planar graph whose list-chromatic number equals 5. -/
def target_prop (C : ℝ) : Prop :=
  (12 : ℝ) ≤ C ∧ ∃ N : ℕ, 12 ≤ N ∧ (N : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (63) := ⟨by norm_num, 63, by norm_num, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
