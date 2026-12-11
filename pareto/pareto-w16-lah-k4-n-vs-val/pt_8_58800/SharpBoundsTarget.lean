/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_lah_k4_n_vs_val/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. L(n,4) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (4 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({4, 6, 8} : Finset ℕ), x ≤ (n : ℝ) ∧ (((Nat.choose (n - 1) (4 - 1)) : ℝ) * ((Nat.factorial n) : ℝ) / ((Nat.factorial 4) : ℝ)) ≤ y

theorem target_point : pareto_pred 8 58800 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 8, by simp, by norm_num, ?_⟩
  rw [show Nat.choose (8 - 1) (4 - 1) = 35 from by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    rfl]
  norm_num [Nat.factorial]

#print axioms target_point

end CrowdSharp.Pareto
