/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w13_hamming_q9_t2_qn_ceil/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Length n vs. 9^n Space -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (3 : ℝ) ≤ x ∧ (729 : ℝ) ≤ y ∧ ∃ n ∈ ({3, 6, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ ((9 : ℝ) ^ n) ≤ y

theorem target_point : pareto_pred 10 3486784401 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 10, by simp, by norm_num, ?_⟩
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
