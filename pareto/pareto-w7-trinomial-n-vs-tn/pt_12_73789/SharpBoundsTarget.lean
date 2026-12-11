/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w7_trinomial_n_vs_tn/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Degree n vs. Central Trinomial T_n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({4, 8, 12} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * k) * Nat.choose (2 * k) k : ℕ) : ℝ)

theorem target_point : pareto_pred 12 73789 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 12, by simp, by norm_num, ?_⟩
  have hcount : (∑ k ∈ Finset.range (12 / 2 + 1),
      Nat.choose 12 (2 * k) * Nat.choose (2 * k) k : ℕ) = 73789 := by decide +kernel
  rw [hcount]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
