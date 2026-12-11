/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w13_divsum_D_n_vs_val/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. D(n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (5 : ℝ) ≤ x ∧ (10 : ℝ) ≤ y ∧ ∃ n ∈ ({5, 10, 20} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.Icc 1 n, ((Nat.divisors k).card : ℝ)) ≤ y

theorem target_point : pareto_pred 20 66 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 20, by simp, by norm_num, ?_⟩
  have h : (∑ k ∈ Finset.Icc 1 20, (Nat.divisors k).card) = 66 := by
    decide
  rw [← Nat.cast_sum, h] <;> norm_num

#print axioms target_point

end CrowdSharp.Pareto
