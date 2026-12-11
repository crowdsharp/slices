import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Hypergraph Uniformity k vs. Baranyai 1-Factor Count C(2k−1, k−1) on K_{2k}^k (`pareto-baranyai-uniformity-vs-doubled-hypergraph-one-factors`):
    2D hyperedge size k vs. exact Baranyai 1-factorization parallel-class count C(2k−1, k−1) on 2k vertices. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 3 ≤ y ∧
  ∃ k : ℕ, 2 ≤ k ∧ k ≤ 4 ∧
    (k : ℝ) ≤ x ∧ y ≤ (Nat.choose (2 * k - 1) (k - 1) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (4) (35) := by
  refine ⟨by norm_num,by norm_num,4,by decide,by decide,by norm_num,?_⟩
  have e : Nat.choose (2*4-1) (4-1) = 35 := rfl
  rw [e]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
