/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_rm_dim_r5_m_vs_dim/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Vars m vs. dim RM(5,m) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (6 : ℝ) ≤ x ∧ (63 : ℝ) ≤ y ∧ ∃ n ∈ ({6, 8, 11} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ i ∈ Finset.range (5 + 1), ((Nat.choose n i) : ℝ)) ≤ y

theorem target_point : pareto_pred 11 1024 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 11, by simp, by norm_num, ?_⟩
  have h : (∑ i ∈ Finset.range (5 + 1), Nat.choose 11 i) = 1024 := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide
  exact_mod_cast h.le

#print axioms target_point

end CrowdSharp.Pareto
