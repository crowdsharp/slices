import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Wolff 3D Hairbrush Kakeya Hausdorff Dimension Lower Bound ((d + 2)/2 = 5/2 at d = 3) (`wolff-3d-hairbrush-kakeya-dimension`):
    Wolff's (d + 2)/2 = 5/2 Hausdorff dimension lower bound on 3-dimensional Kakeya sets. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ ((3 : ℝ) + 2) / 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (5 / 2) := by norm_num [target_prop]
end SharpBounds

#print axioms SharpBounds.target_bound
