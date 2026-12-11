import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Median-of-Means Odd Block Count k = 2r + 1 vs. Majority Failure Tail at Per-Block Error p = 1/4 (`pareto-mom-blocks-vs-confidence-tail`):
    2D Median-of-Means block count k = 2r + 1 vs. exact binomial majority failure probability at p = 1/4. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧
  ∃ r : ℕ, ((2 * r + 1 : ℕ) : ℝ) ≤ x ∧
    (∑ j ∈ (Finset.range (2 * r + 2)).filter (fun j => r + 1 ≤ j),
      (Nat.choose (2 * r + 1) j : ℝ) * ((1 / 4 : ℝ) ^ j) * ((3 / 4 : ℝ) ^ (2 * r + 1 - j))) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3) (5/32) := by
  refine ⟨by norm_num,by norm_num,1,by norm_num,?_⟩
  have hs : (Finset.range (2*1+2)).filter (fun j => 1+1≤j) = {2,3} := by decide
  rw [hs]
  norm_num [Nat.choose]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
