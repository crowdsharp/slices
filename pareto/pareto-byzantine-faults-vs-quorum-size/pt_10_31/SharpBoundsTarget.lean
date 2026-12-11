import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-byzantine-faults-vs-quorum-size/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Byzantine Traitors f vs. Minimum Asynchronous BFT Cluster Size n = 3f + 1 (`pareto-byzantine-faults-vs-quorum-size`):
    2D Byzantine fault tolerance f vs. minimum replica count 3f + 1 Pareto frontier (1 ≤ f ≤ 10). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 4 ≤ y ∧
  ∃ f : ℕ, 1 ≤ f ∧ f ≤ 10 ∧
    x ≤ (f : ℝ) ∧
    ((3 * f + 1 : ℕ) : ℝ) ≤ y

theorem target_point : pareto_pred (10) (31) := by
  exact ⟨by norm_num, by norm_num, 10, by decide, by decide, by norm_num, by norm_num⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
