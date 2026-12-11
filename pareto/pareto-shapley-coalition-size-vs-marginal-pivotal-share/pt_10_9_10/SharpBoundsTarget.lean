/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-shapley-coalition-size-vs-marginal-pivotal-share/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Monopoly vs. Competitive Glove-Market Size n vs. Scarce-Side Shapley Payoff Share 1 − 2 / (n(n − 1)) (`pareto-shapley-coalition-size-vs-marginal-pivotal-share`):
    2D market size n vs. scarce-holder Shapley share (n − 1)/n frontier across 2 ≤ n ≤ 10. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧ y < 1 ∧
  ∃ n : ℕ, 2 ≤ n ∧ n ≤ 10 ∧
    (n : ℝ) ≤ x ∧
    y ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ)

theorem target_point : pareto_pred 10 (9/10) := by
  exact ⟨by norm_num,by norm_num,by norm_num,10,by decide,by decide,by norm_num,by norm_num⟩

#print axioms target_point

end CrowdSharp.Pareto
