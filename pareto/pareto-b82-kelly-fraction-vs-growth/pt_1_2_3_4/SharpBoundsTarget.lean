/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_b82_kelly_fraction_vs_growth/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Bet Fraction f/f* vs. Compound Growth Rate & Variance -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ x ≤ 1 ∧ 0 < y ∧ ∀ f ∈ Set.Icc x 1, y ≤ 1 - (1 - f) ^ 2

theorem target_point : pareto_pred (1/2) (3/4) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro f hf
  have h₁ : 0 ≤ 1-f := sub_nonneg.mpr hf.2
  have h₂ : 1-f ≤ (1/2:ℝ) := by linarith only [hf.1]
  have hs := pow_le_pow_left₀ h₁ h₂ 2
  nlinarith only [hs]

#print axioms target_point

end CrowdSharp.Pareto
