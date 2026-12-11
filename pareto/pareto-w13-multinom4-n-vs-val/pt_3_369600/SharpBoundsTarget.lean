/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w13_multinom4_n_vs_val/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorial.Basic

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. (4n)!/(n!)^4 -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (1 : ℝ) ≤ x ∧ (24 : ℝ) ≤ y ∧ ∃ n ∈ ({1, 2, 3} : Finset ℕ), x ≤ (n : ℝ) ∧ (((Nat.factorial (4 * n)) : ℝ) / (((Nat.factorial n) : ℝ) ^ 4)) ≤ y

theorem target_point : pareto_pred 3 369600 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 3, by simp, by norm_num, ?_⟩
  norm_num [Nat.factorial]

#print axioms target_point

end CrowdSharp.Pareto
