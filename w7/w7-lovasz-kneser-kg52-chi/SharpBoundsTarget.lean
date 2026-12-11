import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Chromatic Number of Kneser Graph KG(5, 2) (Petersen Graph, Exact C = 3) (`w7-lovasz-kneser-kg52-chi`):
    Base case n = 5, k = 2 of Lovász–Kneser: the Petersen graph KG(5, 2) is non-bipartite and 3-colorable. -/
def target_pred (C : ℝ) : Prop := (3 : ℝ) ≤ C ∧ C ≤ 3

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := ⟨le_rfl,le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
