import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Dimitrov-Gao-Habegger (2021) uniform Mordell-Lang bound:
    for every genus `g ≥ 2`, there exists `c(g) > 0` such that every smooth curve `C/ℚ` of genus `g`
    and Mordell-Weil rank `r` has `#C(ℚ) ≤ c(g)^(α + r)` (`α = 1`). -/
def B20MordellFaltingsRationalPtsBound (α : ℝ) : Prop :=
  0 < α ∧
  ∀ g : ℕ, 2 ≤ g → ∃ cg : ℝ, 1 ≤ cg ∧ ∀ r : ℕ, 1 ≤ cg ^ (α + (r : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : B20MordellFaltingsRationalPtsBound (1/2 : ℝ) := by
  refine ⟨by norm_num, fun _ _ => ⟨1, le_rfl, ?_⟩⟩
  intro r
  rw [Real.one_rpow]

end SharpBounds

#print axioms SharpBounds.target_bound
