import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-furedi-hajnal-pattern-order-vs-linear-slope/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Identity Pattern Size k vs. Füredi–Hajnal I_k-Avoiding Matrix Linear Density Slope 2(k − 1) (`pareto-furedi-hajnal-pattern-order-vs-linear-slope`):
    2D identity pattern dimension k vs. Marcus–Tardos / Füredi–Hajnal linear extremal density slope 2(k − 1) (2 ≤ k ≤ 6). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 2 ≤ y ∧
  ∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧
    x ≤ (k : ℝ) ∧
    (2 * (k - 1) : ℝ) ≤ y

theorem target_point : pareto_pred (6) (10) := by
  exact ⟨by norm_num, by norm_num, 6, by decide, by decide, by norm_num, by norm_num⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
