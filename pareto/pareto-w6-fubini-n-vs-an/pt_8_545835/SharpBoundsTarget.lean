import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w6-fubini-n-vs-an`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Elements n vs. Ordered Bell Number a(n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({4, 6, 8} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j)) * (Nat.choose k j : ℤ) * (j : ℤ) ^ n) : ℝ)

theorem target_point : pareto_pred (8) (545835) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 8, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true], by norm_num, ?_⟩
  norm_num [Finset.sum_range_succ, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_zero_succ]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
