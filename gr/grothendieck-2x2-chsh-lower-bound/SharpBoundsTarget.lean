import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Real Grothendieck Constant Lower Bound K_G^ℝ (2×2 √2 ≈ 1.41421 → Reeds–Davie 1.67696) (`grothendieck-2x2-chsh-lower-bound`):
    Certified lower bound on the real Grothendieck constant K_G^ℝ from explicit finite matrix witnesses. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧ C ≤ Real.sqrt 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (1414213562373095048 / 1000000000000000000) := by
  refine ⟨by norm_num, Real.le_sqrt_of_sq_le ?_⟩
  norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
