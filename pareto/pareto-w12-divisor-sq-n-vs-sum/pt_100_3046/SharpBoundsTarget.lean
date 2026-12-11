/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w12_divisor_sq_n_vs_sum/ -/

import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale N vs. Ramanujan–Wilson Sum ∑d(n)² -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  25 ≤ x ∧ 1 ≤ y ∧ ∃ N ∈ ({25, 50, 100} : Finset ℕ), (N : ℝ) ≤ x ∧ y ≤ ((∑ n ∈ Finset.Icc 1 N, (Nat.divisors n).card ^ 2 : ℕ) : ℝ)

set_option maxRecDepth 4096 in
theorem target_point : pareto_pred 100 3046 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 100, by simp, by norm_num, ?_⟩
  have h : (∑ n ∈ Finset.Icc 1 100, (Nat.divisors n).card ^ 2 : ℕ) = 3046 := by
    decide +kernel
  rw [h]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
