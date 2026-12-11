/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-myerson-bidders-vs-uniform-optimal-revenue/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Uniform[0, 1] Bidder Count N vs. Myerson Optimal Reserve-1/2 Expected Revenue (N − 1 + (1/2)ᴺ) / (N + 1) (`pareto-myerson-bidders-vs-uniform-optimal-revenue`):
    2D bidder count N vs. exact Myerson optimal expected revenue (N − 1 + 2^{−N}) / (N + 1) across 1 ≤ N ≤ 5. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧
  ∃ n : ℕ, 1 ≤ n ∧ n ≤ 5 ∧
    (n : ℝ) ≤ x ∧
    y ≤ (((n - 1 : ℕ) : ℝ) + ((1 / 2 : ℝ) ^ n)) / ((n + 1 : ℕ) : ℝ)

theorem target_point : pareto_pred 5 (43/64) := by
  exact ⟨by norm_num,by norm_num,5,by decide,by decide,by norm_num,by norm_num⟩

#print axioms target_point

end CrowdSharp.Pareto
