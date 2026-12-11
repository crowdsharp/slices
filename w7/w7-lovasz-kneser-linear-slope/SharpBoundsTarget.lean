import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Lovász–Kneser Chromatic Slope in n (χ(KG(n, k)) = C·n − 2k + 2, Exact C = 1) (`w7-lovasz-kneser-linear-slope`):
    Lovász's theorem proves χ(KG(n, k)) grows with exact slope C = 1 in n for every fixed k. -/
def target_pred (C : ℝ) : Prop := (1 : ℝ) ≤ C ∧ C ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := ⟨le_rfl,le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
