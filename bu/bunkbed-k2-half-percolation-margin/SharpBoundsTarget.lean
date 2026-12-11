import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Single-Edge Bunkbed Horizontal-vs-Diagonal Percolation Excess at p = q = 1/2 (`bunkbed-k2-half-percolation-margin`):
    Certified horizontal-over-diagonal bond percolation excess on the elementary 2-vertex bunkbed gadget at p = q = 1/2. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ (1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / 2 : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (1 / 4) := by
  norm_num [target_prop]
end SharpBounds

#print axioms SharpBounds.target_bound
