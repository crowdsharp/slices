/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w13_helm_zagreb1_n_vs_val/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. Helm Graph H_n First Zagreb Index M₁(H_n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (3 : ℝ) ≤ x ∧ (60 : ℝ) ≤ y ∧ ∃ n ∈ ({3, 6, 9} : Finset ℕ), x ≤ (n : ℝ) ∧ ((n : ℝ) ^ 2 + 17 * (n : ℝ)) ≤ y

theorem target_point : pareto_pred 9 234 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 9, by simp, by norm_num, ?_⟩
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
