/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w6_totient_n_vs_phi_sum/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale N vs. Summatory Totient Φ(N) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  20 ≤ x ∧ 1 ≤ y ∧ ∃ N ∈ ({20, 50, 80} : Finset ℕ), (N : ℝ) ≤ x ∧ y ≤ ((∑ n ∈ Finset.Icc 1 N, Nat.totient n : ℕ) : ℝ)

set_option maxRecDepth 4096 in
theorem target_point : pareto_pred 80 1966 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 80, by simp, by norm_num, ?_⟩
  have h : (∑ n ∈ Finset.Icc 1 80, Nat.totient n : ℕ) = 1966 := by
    decide +kernel
  rw [h] <;> norm_num

#print axioms target_point

end CrowdSharp.Pareto
