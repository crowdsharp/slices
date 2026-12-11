/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-schwartz-zippel-grid-size-vs-pit-soundness/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Sampling Grid Ratio |S| / d vs. Schwartz–Zippel Polynomial Nonzero Detection Probability 1 − d / |S| (`pareto-schwartz-zippel-grid-size-vs-pit-soundness`):
    2D grid-to-degree ratio |S|/d vs. guaranteed PIT detection probability 1 − d/|S| Pareto frontier. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 < x ∧ 0 < y ∧ y < 1 ∧
  ∃ (d s : ℕ), 1 ≤ d ∧ d < s ∧ s ≤ 32 ∧
    (s : ℝ) / (d : ℝ) ≤ x ∧
    y ≤ 1 - (d : ℝ) / (s : ℝ)

theorem target_point : pareto_pred 32 (31/32) := by
  exact ⟨by norm_num,by norm_num,by norm_num,1,32,by decide,by decide,by decide,by norm_num,by norm_num⟩

#print axioms target_point

end CrowdSharp.Pareto
