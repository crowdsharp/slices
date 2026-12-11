/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_fuss_cat_9_n_vs_val/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. C^(9)_n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (1 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({1, 2, 3} : Finset ℕ), x ≤ (n : ℝ) ∧ (((Nat.choose (9 * n) n) : ℝ) / ((8 * n + 1) : ℝ)) ≤ y

theorem target_point : pareto_pred 3 117 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 3, by simp, by norm_num, ?_⟩
  rw [show Nat.choose (9 * 3) 3 = 2925 from by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
