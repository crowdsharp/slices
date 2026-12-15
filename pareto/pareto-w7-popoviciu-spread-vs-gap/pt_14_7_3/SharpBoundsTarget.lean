import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Pairwise Squared Spread S = ∑(xᵢ − xⱼ)² vs. Exact Quadratic Popoviciu Gap S / 6 (`pareto-w7-popoviciu-spread-vs-gap`):
    2D spread S ≥ 0 vs. exact Popoviciu quadratic gap S/6. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 6 * y ≤ x

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

/-- The triple (0,1,3) realizes both coordinates of the frontier point. -/
theorem realizedByZeroOneThree :
    let x : ℝ := 0
    let y : ℝ := 1
    let z : ℝ := 3
    (x-y)^2+(y-z)^2+(z-x)^2 = 14 ∧
      x^2+y^2+z^2+3*((x+y+z)/3)^2-
        2*(((x+y)/2)^2+((y+z)/2)^2+((z+x)/2)^2) = 7/3 := by
  norm_num

theorem target_point : pareto_pred (14 : ℝ) (7 / 3 : ℝ) := by
  norm_num [pareto_pred]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
