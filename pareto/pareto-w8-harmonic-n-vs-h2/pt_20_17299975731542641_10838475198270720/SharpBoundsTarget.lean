/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w8_harmonic_n_vs_h2/ -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.NormNum.BigOperators

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Terms n vs. Basel Partial Sum H_n^(2) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({5, 10, 20} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2)

theorem target_point : pareto_pred 20 (17299975731542641 / 10838475198270720) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 20, by simp, by norm_num, ?_⟩
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
