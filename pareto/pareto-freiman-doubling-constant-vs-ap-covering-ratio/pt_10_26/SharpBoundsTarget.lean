import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-freiman-doubling-constant-vs-ap-covering-ratio/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Finite Integer Set Size k vs. Freiman 3k − 4 Threshold Maximum Doubling Ratio (3k − 4) / k (`pareto-freiman-doubling-constant-vs-ap-covering-ratio`):
    2D set cardinality k vs. Freiman single-AP sumset threshold 3k − 4 frontier across 3 ≤ k ≤ 10. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 5 ≤ y ∧
  ∃ k : ℕ, 3 ≤ k ∧ k ≤ 10 ∧
    (k : ℝ) ≤ x ∧ y ≤ (3 * k - 4 : ℕ)

theorem target_point : pareto_pred (10) (26) := by
  exact ⟨by norm_num, by norm_num, 10, by decide, by decide, by norm_num, by norm_num⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
