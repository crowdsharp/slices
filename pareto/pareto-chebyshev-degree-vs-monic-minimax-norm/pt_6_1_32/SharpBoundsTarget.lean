/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-chebyshev-degree-vs-monic-minimax-norm/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Monic Polynomial Degree n vs. Exact Chebyshev Minimax L∞[−1, 1] Floor 2¹⁻ⁿ (`pareto-chebyshev-degree-vs-monic-minimax-norm`):
    2D monic polynomial degree n vs. exact Chebyshev minimax norm 2^{1−n} across 1 ≤ n ≤ 6. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ 6 ∧
    x ≤ (n : ℝ) ∧
    y ≤ (1 / 2 : ℝ) ^ (n - 1)

theorem target_point : pareto_pred 6 (1/32) := by
  exact ⟨by norm_num,by norm_num,6,by decide,by decide,by norm_num,by norm_num⟩

#print axioms target_point

end CrowdSharp.Pareto
