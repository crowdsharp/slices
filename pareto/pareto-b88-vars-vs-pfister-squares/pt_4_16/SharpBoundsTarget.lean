import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Variables n vs. Pfister Rational Squares Bound 2^n (Hilbert 17th) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 2 ≤ y ∧ ∃ (n : ℕ), 1 ≤ n ∧ x ≤ (n : ℝ) ∧ ((2 ^ n : ℕ) : ℝ) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (4 : ℝ) (16 : ℝ) := by
  refine ⟨by norm_num,by norm_num,4,by decide,le_rfl,?_⟩
  norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
