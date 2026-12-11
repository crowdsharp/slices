/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_turan_r12_n_vs_val/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. Complete 12-Partite Turán Edges t_12(12n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (264 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 4, 6} : Finset ℕ), x ≤ (n : ℝ) ∧ ((66 : ℝ) * ((n : ℝ) ^ 2)) ≤ y

theorem target_point : pareto_pred 6 2376 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 6, by simp, by norm_num, ?_⟩
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
