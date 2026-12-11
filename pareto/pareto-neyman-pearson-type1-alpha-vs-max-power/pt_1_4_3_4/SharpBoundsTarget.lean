import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-neyman-pearson-type1-alpha-vs-max-power/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Type-I False-Positive Size α vs. Optimal Neyman–Pearson Power β*(α) on Symmetric 3:1 Binary Channel (`pareto-neyman-pearson-type1-alpha-vs-max-power`):
    2D piecewise-linear Neyman–Pearson ROC curve (Type-I size α vs. UMP power β*(α)) on the 3:1 binary channel. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
  ∃ φ₀ φ₁ : ℝ, 0 ≤ φ₀ ∧ φ₀ ≤ 1 ∧ 0 ≤ φ₁ ∧ φ₁ ≤ 1 ∧
    (3 / 4 : ℝ) * φ₀ + (1 / 4 : ℝ) * φ₁ ≤ x ∧
    y ≤ (1 / 4 : ℝ) * φ₀ + (3 / 4 : ℝ) * φ₁

theorem target_point : pareto_pred (1/4) (3/4) := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, 0, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
