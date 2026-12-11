/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w9_involutions_n_vs_in/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. Symmetric Group Involutions I_n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({5, 8, 12} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ k ∈ Finset.range (n / 2 + 1), Nat.factorial n / (Nat.factorial (n - 2 * k) * 2 ^ k * Nat.factorial k) : ℕ) : ℝ)

theorem target_point : pareto_pred 12 140152 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 12, by simp, by norm_num, ?_⟩
  norm_num [Finset.sum_range_succ, Nat.factorial]

#print axioms target_point

end CrowdSharp.Pareto
