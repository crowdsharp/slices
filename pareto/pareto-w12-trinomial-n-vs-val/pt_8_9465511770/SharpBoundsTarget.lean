/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w12_trinomial_n_vs_val/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. Balanced Trinomial (3n)!/(n!)³ -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({3, 5, 8} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((Nat.choose (3 * n) n * Nat.choose (2 * n) n : ℕ) : ℝ)

theorem target_point : pareto_pred 8 9465511770 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 8, by simp, by norm_num, ?_⟩
  norm_num [Nat.choose_eq_factorial_div_factorial (show 8 ≤ 3 * 8 by decide),
    Nat.choose_eq_factorial_div_factorial (show 8 ≤ 2 * 8 by decide), Nat.factorial]

#print axioms target_point

end CrowdSharp.Pareto
