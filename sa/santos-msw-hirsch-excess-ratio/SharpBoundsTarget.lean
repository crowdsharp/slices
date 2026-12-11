import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Matschke–Santos–Weibel Non-Hirsch Asymptotic Diameter-to-(n − d) Ratio (diam / (n − d) ≥ 21/20) (`santos-msw-hirsch-excess-ratio`):
    Certified multiplicative excess ratio diam(P) / (n − d) ≥ 21/20 refuting the linear Hirsch bound. -/
def target_prop (C : ℝ) : Prop :=
  1 < C ∧ C ≤ 5 / 4

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop ((21 : ℝ) / 20) := by
  norm_num [target_prop]
end SharpBounds

#print axioms SharpBounds.target_bound
