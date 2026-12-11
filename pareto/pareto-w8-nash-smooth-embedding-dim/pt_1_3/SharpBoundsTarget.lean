import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Manifold Dimension n vs. Günther Smooth Isometric Embedding Ambient Dimension n(n+5)/2 (`pareto-w8-nash-smooth-embedding-dim`):
    2D manifold dimension n vs. Günther's smooth isometric embedding quadratic dimension bound. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 ≤ y ∧ x * (x + 5) / 2 ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (1) (3) := by norm_num [pareto_pred]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
