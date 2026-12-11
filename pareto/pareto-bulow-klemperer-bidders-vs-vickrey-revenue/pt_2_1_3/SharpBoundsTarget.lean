import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-bulow-klemperer-bidders-vs-vickrey-revenue/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Zero-Reserve Vickrey Bidders M = N + 1 vs. Expected Second-Highest Bid Revenue (M − 1) / (M + 1) (`pareto-bulow-klemperer-bidders-vs-vickrey-revenue`):
    2D zero-reserve Vickrey bidder count M vs. expected revenue (M − 1)/(M + 1) across 2 ≤ M ≤ 6. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧
  ∃ m : ℕ, 2 ≤ m ∧ m ≤ 6 ∧
    (m : ℝ) ≤ x ∧
    y ≤ ((m - 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)

theorem target_point : pareto_pred (2) (1/3) := by
  refine ⟨by norm_num, by norm_num, 2, by decide, by decide, by norm_num, ?_⟩
  norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
