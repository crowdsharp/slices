import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w12-apery-z2-n-vs-an`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. Apéry ζ(2) Number a_n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({3, 5, 8} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 * Nat.choose (n + k) k : ℕ) : ℝ)

theorem target_point : pareto_pred (3) (147) := by
  refine ⟨by norm_num, by norm_num, 3, by decide, by norm_num, ?_⟩
  have hsum : (∑ k ∈ Finset.range (3 + 1), (Nat.choose 3 k) ^ 2 * Nat.choose (3 + k) k : ℕ) = 147 := of_decide_eq_true rfl
  rw [hsum]
  norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
