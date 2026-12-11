/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_rm_dim_r6_m_vs_dim/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Vars m vs. dim RM(6,m) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (7 : ℝ) ≤ x ∧ (127 : ℝ) ≤ y ∧ ∃ n ∈ ({7, 9, 12} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ i ∈ Finset.range (6 + 1), ((Nat.choose n i) : ℝ)) ≤ y

theorem target_point : pareto_pred 12 2510 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 12, by simp, by norm_num, ?_⟩
  have h : (∑ i ∈ Finset.range (6 + 1), Nat.choose 12 i) = 2510 := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide
  exact_mod_cast h.le

#print axioms target_point

end CrowdSharp.Pareto
