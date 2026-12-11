/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w13_hamming_q9_t2_n_vs_vol/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Length n vs. V_9(n, 2) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (3 : ℝ) ≤ x ∧ (217 : ℝ) ≤ y ∧ ∃ n ∈ ({3, 6, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ (1 + (8 : ℝ) * (n : ℝ) + ((8 : ℝ) ^ 2) * ((Nat.choose n 2) : ℝ)) ≤ y

theorem target_point : pareto_pred 10 2961 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 10, by simp, by norm_num, ?_⟩
  rw [show Nat.choose 10 2 = 45 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
