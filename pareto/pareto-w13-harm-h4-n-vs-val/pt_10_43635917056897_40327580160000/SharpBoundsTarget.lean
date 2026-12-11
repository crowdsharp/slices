/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w13_harm_h4_n_vs_val/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. H_n^(4) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 5, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 4)) ≤ y

theorem target_point : pareto_pred 10 (43635917056897/40327580160000) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 10, by simp, by norm_num, ?_⟩
  have hs : Finset.Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hs]
  norm_num [Finset.sum_insert]

#print axioms target_point

end CrowdSharp.Pareto
