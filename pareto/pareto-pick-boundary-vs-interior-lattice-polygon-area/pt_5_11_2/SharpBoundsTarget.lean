import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-pick-boundary-vs-interior-lattice-polygon-area/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Interior Lattice Points I vs. Pick Polygon Area I + B/2 − 1 at Minimal Boundary B = 3 (`pareto-pick-boundary-vs-interior-lattice-polygon-area`):
    2D interior lattice count I vs. exact B=3 lattice triangle area I + 1/2 frontier across 0 ≤ I ≤ 5. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 ≤ x ∧ 1 / 2 ≤ y ∧
  ∃ I : ℕ, I ≤ 5 ∧
    (I : ℝ) ≤ x ∧ y ≤ (I : ℝ) + 1 / 2

theorem target_point : pareto_pred (5) (11/2) := by
  exact ⟨by norm_num, by norm_num, 5, by decide, by norm_num, by norm_num⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
