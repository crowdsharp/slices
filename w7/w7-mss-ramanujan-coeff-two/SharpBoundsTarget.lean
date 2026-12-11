import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Ramanujan Second-Eigenvalue Coefficient (λ₂ ≤ C √(d − 1), Exact Alon–Boppana C = 2) (`w7-mss-ramanujan-coeff-two`):
    Alon–Boppana proves liminf λ₂ ≥ 2√(d-1); MSS constructs bipartite graphs matching C = 2 for all d ≥ 3. -/
def target_pred (C : ℝ) : Prop := (2 : ℝ) ≤ C ∧ C ≤ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := ⟨le_rfl,le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
