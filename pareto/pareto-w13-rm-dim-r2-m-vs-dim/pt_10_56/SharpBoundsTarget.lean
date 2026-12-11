/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w13_rm_dim_r2_m_vs_dim/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Vars m vs. dim RM(2, m) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (3 : ℝ) ≤ x ∧ (7 : ℝ) ≤ y ∧ ∃ n ∈ ({3, 6, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ i ∈ Finset.range (2 + 1), ((Nat.choose n i) : ℝ)) ≤ y

private theorem partial_choose (n : ℕ) :
    (∑ i ∈ Finset.range (2 + 1), ((Nat.choose n i) : ℝ)) =
      1 + (n : ℝ) + (Nat.choose n 2 : ℝ) := by
  simp [Finset.sum_range_succ]
theorem target_point : pareto_pred 10 56 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 10, by simp, by norm_num, ?_⟩
  rw [partial_choose]
  rw [show Nat.choose 10 2 = 45 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
