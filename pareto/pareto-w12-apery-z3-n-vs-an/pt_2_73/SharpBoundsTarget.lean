import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w12-apery-z3-n-vs-an`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Order n vs. Apéry ζ(3) Number A_n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({2, 4, 6} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 * (Nat.choose (n + k) k) ^ 2 : ℕ) : ℝ)

theorem target_point : pareto_pred (2) (73) := by
  refine ⟨by norm_num,by norm_num,2,by decide,by norm_num,?_ ⟩
  exact_mod_cast (show 73 ≤ ∑ k ∈ Finset.range (2+1), (Nat.choose 2 k)^2*(Nat.choose (2+k) k)^2 by
    simp only [Nat.choose_eq_fast_choose]
    decide +kernel)

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
