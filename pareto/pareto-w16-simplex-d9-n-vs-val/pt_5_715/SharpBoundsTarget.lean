/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_simplex_d9_n_vs_val/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. 9-Simplex -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (1 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({1, 3, 5} : Finset ℕ), x ≤ (n : ℝ) ∧ (((Nat.choose (n + 8) 9) : ℝ)) ≤ y

theorem target_point : pareto_pred 5 715 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 5, by simp, by norm_num, ?_⟩
  rw [show Nat.choose ((5 : ℕ) + 8) 9 = 715 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
