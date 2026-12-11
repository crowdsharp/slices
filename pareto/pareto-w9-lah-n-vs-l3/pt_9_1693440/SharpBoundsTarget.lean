/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w9_lah_n_vs_l3/ -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Size n vs. 3-List Lah Number L(n, 3) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({5, 7, 9} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((Nat.choose (n - 1) 2 * (Nat.factorial n / 6) : ℕ) : ℝ)

theorem target_point : pareto_pred 9 1693440 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 9, by simp, by norm_num, ?_⟩
  have h : Nat.choose (9 - 1) 2 * (Nat.factorial 9 / 6) = 1693440 := by decide +kernel
  rw [h]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
