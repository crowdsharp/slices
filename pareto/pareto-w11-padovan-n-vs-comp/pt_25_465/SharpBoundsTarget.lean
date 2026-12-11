/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w11_padovan_n_vs_comp/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Sum n vs. Padovan {2, 3}-Part Compositions -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  10 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({10, 18, 25} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ b ∈ Finset.range (n / 3 + 1), if (n - 3 * b) % 2 = 0 then Nat.choose ((n - 3 * b) / 2 + b) b else 0 : ℕ) : ℝ)

theorem target_point : pareto_pred 25 465 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 25, by simp, by norm_num, ?_⟩
  have h : (∑ b ∈ Finset.range (25 / 3 + 1),
      if (25 - 3 * b) % 2 = 0 then Nat.choose ((25 - 3 * b) / 2 + b) b else 0 : ℕ)
      = 465 := by decide +kernel
  rw [h]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
