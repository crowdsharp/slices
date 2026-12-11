/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w13_kneser_k3_edges_n_vs_val/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. Kneser Graph KG(n, 3) Edge Count -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (6 : ℝ) ≤ x ∧ (10 : ℝ) ≤ y ∧ ∃ n ∈ ({6, 9, 12} : Finset ℕ), x ≤ (n : ℝ) ∧ (((Nat.choose n 3) : ℝ) * ((Nat.choose (n - 3) 3) : ℝ) / 2) ≤ y

theorem target_point : pareto_pred 12 9240 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 12, by simp, by norm_num, ?_⟩
  rw [show Nat.choose 12 3 = 220 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  rw [show Nat.choose (12 - 3) 3 = 84 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
