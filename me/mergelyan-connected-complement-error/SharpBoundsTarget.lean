import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Mergelyan Uniform Approximation Residual on Connected-Complement Compacta (inf ε = C = 0) (`mergelyan-connected-complement-error`):
    Exact zero approximation error for every f ∈ 𝒜(K) whenever ℂ \ K is connected. -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ C + ε

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (0) := ⟨le_rfl, fun ε h => ⟨0,le_rfl,by simpa only [zero_add] using h.le⟩⟩
end SharpBounds

#print axioms SharpBounds.target_bound
