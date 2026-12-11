/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w6_randic_path_n_vs_rn/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Vertices n vs. Path Randić Index R(P_n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  6 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({6, 10, 16} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((n - 3 : ℕ) : ℝ) / 2 + Real.sqrt 2

theorem target_point : pareto_pred 16 (197855339 / 25000000) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 16, by simp, by norm_num, ?_⟩
  have h : (141421356 / 100000000 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  norm_num only [Nat.reduceSub, Nat.cast_ofNat]
  linarith only [h]

#print axioms target_point

end CrowdSharp.Pareto
