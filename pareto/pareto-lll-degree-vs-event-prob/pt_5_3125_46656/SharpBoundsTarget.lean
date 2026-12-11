/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-lll-degree-vs-event-prob/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Lovász Local Lemma Dependency Degree d vs. Maximum Provable Bad-Event Probability p_max(d) (`pareto-lll-degree-vs-event-prob`):
    2D dependency degree d vs. exact LLL witness probability threshold d^d / (d+1)^{d+1}. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧
  ∃ (d : ℕ) (z : ℝ),
    1 ≤ d ∧ x ≤ (d : ℝ) ∧ 0 ≤ z ∧ z < 1 ∧
    y ≤ z * ((1 - z) ^ d)

theorem target_point : pareto_pred 5 (3125 / 46656) := by
  refine ⟨by norm_num, by norm_num, 5, 1/6, by decide, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
