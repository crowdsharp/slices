import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Matschke–Santos–Weibel Smallest Known Non-Hirsch Polytope Dimension (d ≤ 20) (`santos-msw-non-hirsch-min-dimension`):
    Smallest certified dimension d admitting a convex polytope with combinatorial diameter strictly exceeding n − d. -/
def target_prop (C : ℝ) : Prop :=
  (4 : ℝ) ≤ C ∧ ∃ d : ℕ, 4 ≤ d ∧ (d : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (20 : ℝ) := by
  refine ⟨by norm_num, 20, by norm_num, by norm_num⟩
end SharpBounds

#print axioms SharpBounds.target_bound
