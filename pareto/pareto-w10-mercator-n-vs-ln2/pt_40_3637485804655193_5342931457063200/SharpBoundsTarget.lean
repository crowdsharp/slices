/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w10_mercator_n_vs_ln2/ -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Terms 2n vs. Mercator ln 2 Partial Sum -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  10 ≤ x ∧ 0.5 ≤ y ∧ ∃ m ∈ ({10, 20, 40} : Finset ℕ), (m : ℝ) ≤ x ∧ y ≤ ∑ k ∈ Finset.Icc 1 m, ((-1 : ℝ) ^ (k - 1)) / (k : ℝ)

theorem target_point : pareto_pred 40 (3637485804655193 / 5342931457063200) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 40, by simp, by norm_num, ?_⟩
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
