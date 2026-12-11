/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w8_gv_n_vs_size_t3/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Length n vs. Finite GV Code Size (d=4) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  10 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({10, 12, 14} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((2 ^ n / (∑ j ∈ Finset.range 4, Nat.choose n j) : ℕ) : ℝ)

theorem target_point : pareto_pred 14 34 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 14, by simp, by norm_num, ?_⟩
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial, Nat.factorial]

#print axioms target_point

end CrowdSharp.Pareto
