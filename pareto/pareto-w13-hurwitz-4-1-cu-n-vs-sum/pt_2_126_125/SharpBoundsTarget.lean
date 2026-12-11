/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w13_hurwitz_4_1_cu_n_vs_sum/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Terms n vs. Hurwitz Zeta ζ(3, 1/4) Partial Sum -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 5, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((4 * k - 3) : ℝ) ^ 3)) ≤ y

theorem target_point : pareto_pred 2 (126/125) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 2, by simp, by norm_num, ?_⟩
  have hs : Finset.Icc (1 : ℕ) 2 = {1, 2} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hs]
  norm_num [Finset.sum_insert]

#print axioms target_point

end CrowdSharp.Pareto
