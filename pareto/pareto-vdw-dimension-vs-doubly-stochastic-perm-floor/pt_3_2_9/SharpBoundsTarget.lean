import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-vdw-dimension-vs-doubly-stochastic-perm-floor/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Matrix Order n vs. Falikman–Egorychev Van der Waerden Permanent Floor n! / nⁿ (`pareto-vdw-dimension-vs-doubly-stochastic-perm-floor`):
    2D matrix order n vs. exact minimum doubly-stochastic permanent n! / nⁿ frontier across 2 ≤ n ≤ 6. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧
  ∃ n : ℕ, 2 ≤ n ∧ n ≤ 6 ∧
    x ≤ (n : ℝ) ∧
    y ≤ (Nat.factorial n : ℝ) / ((n : ℝ) ^ n)

theorem target_point : pareto_pred (3) (2/9) := by
  refine ⟨by norm_num, by norm_num, 3, by decide, by decide, le_rfl, ?_⟩
  norm_num [Nat.factorial_succ]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
