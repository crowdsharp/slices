/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w9_catalan_terms_vs_val/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Terms 2N vs. Catalan β(2) Partial Sum -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 0.8 < y ∧ ∃ m ∈ ({4, 10, 20} : Finset ℕ), (m : ℝ) ≤ x ∧ y ≤ ∑ k ∈ Finset.range m, ((-1 : ℝ) ^ k) / ((2 * (k : ℝ) + 1) ^ 2)

theorem target_point : pareto_pred 20 (25526454212104235663244470816 / 27877848198120595102703900625) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 20, by simp, by norm_num, ?_⟩
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
