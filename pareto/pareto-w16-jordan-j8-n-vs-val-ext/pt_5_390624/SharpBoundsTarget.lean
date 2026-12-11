/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_jordan_j8_n_vs_val_ext/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. J_8(n) (Extended Window) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (255 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 3, 5} : Finset ℕ), x ≤ (n : ℝ) ∧ ((n : ℝ) ^ 8 * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / ((p : ℝ) ^ 8))) ≤ y

theorem target_point : pareto_pred 5 390624 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 5, by simp, by norm_num, ?_⟩
  have h : (5 : ℕ).primeFactors = {5} := by decide +kernel
  norm_num [h]

#print axioms target_point

end CrowdSharp.Pareto
