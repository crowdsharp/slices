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
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w8-schroder-n-vs-sn`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Length n vs. Large Schröder Number S_n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({4, 7, 10} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ k ∈ Finset.range (n + 1), (Nat.choose (n + k) (2 * k) * Nat.choose (2 * k) k) / (k + 1) : ℕ) : ℝ)

theorem target_point : pareto_pred (10) (1037718) := by
  refine ⟨by norm_num, by norm_num, 10, by decide, by norm_num, ?_⟩
  have hsum : (∑ k ∈ Finset.range (10 + 1), (Nat.choose (10 + k) (2 * k) * Nat.choose (2 * k) k) / (k + 1) : ℕ) = 1037718 := of_decide_eq_true rfl
  rw [hsum]
  norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
