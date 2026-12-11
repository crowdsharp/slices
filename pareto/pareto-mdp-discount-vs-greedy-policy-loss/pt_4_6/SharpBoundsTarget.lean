/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-mdp-discount-vs-greedy-policy-loss/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — MDP Planning Horizon 1 / (1 − γ) vs. Singh–Yee Greedy Policy Amplification 2γ / (1 − γ) (`pareto-mdp-discount-vs-greedy-policy-loss`):
    2D MDP effective horizon 1/(1−γ) vs. Singh–Yee greedy policy suboptimality factor 2γ/(1−γ). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 < x ∧ 0 < y ∧
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
    x ≤ 1 / (1 - γ) ∧
    (2 * γ) / (1 - γ) ≤ y ∧
    ∀ (ε D : ℝ), 0 ≤ ε → 0 ≤ D → D ≤ γ * D + 2 * γ * ε → D ≤ y * ε

theorem target_point : pareto_pred 4 6 := by
  refine ⟨by norm_num, by norm_num, 3/4, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro ε D _ _ h
  linarith

#print axioms target_point

end CrowdSharp.Pareto
