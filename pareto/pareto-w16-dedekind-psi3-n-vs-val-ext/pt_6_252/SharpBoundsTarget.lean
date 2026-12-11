/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_dedekind_psi3_n_vs_val_ext/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. ψ_3(n) (Extended Window) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (2 : ℝ) ≤ x ∧ (9 : ℝ) ≤ y ∧ ∃ n ∈ ({2, 4, 6} : Finset ℕ), x ≤ (n : ℝ) ∧ ((n : ℝ) ^ 3 * ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 3))) ≤ y

theorem target_point : pareto_pred 6 252 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 6, by simp, by norm_num, ?_⟩
  have h : (Nat.primeFactors 6) = ({2, 3} : Finset ℕ) := by
    change Nat.primeFactors (2 * 3) = _
    rw [Nat.primeFactors_mul (by decide) (by decide), (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors] <;> decide
  rw [h]
  norm_num [Finset.prod_insert]

#print axioms target_point

end CrowdSharp.Pareto
