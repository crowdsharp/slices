import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Boundary Lattice Points B ≥ 3 (I = 0) vs. Pick Polygon Area B/2 − 1 (`pareto-w8-pick-boundary-vs-area`):
    2D boundary lattice point count B ≥ 3 vs. exact Pick area B/2 − 1 when I = 0. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 0 ≤ y ∧ y ≤ x / 2 - 1

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

def rectangleGrid : Finset (ℕ × ℕ) := (Finset.Icc 0 1).product (Finset.Icc 0 2)

theorem rectangleHasSixBoundaryPoints :
    rectangleGrid.card = 6 ∧ ∀ z ∈ rectangleGrid, z.1 = 0 ∨ z.1 = 1 := by
  constructor
  · decide
  · intro z hz
    have h := (Finset.mem_Icc.mp (Finset.mem_product.mp hz).1).2
    omega

theorem target_point : pareto_pred (6 : ℝ) (2 : ℝ) := by
  norm_num [pareto_pred]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
