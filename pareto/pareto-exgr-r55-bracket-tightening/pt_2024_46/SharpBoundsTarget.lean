import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-exgr-r55-bracket-tightening`) -/



namespace CrowdSharp.Pareto

/-- Locked 2D Pareto Frontier Specification (`pareto-exgr-r55-bracket-tightening`):
    Classical Ramsey Number R(5, 5) Upper-Bound Tightening Timeline (70 → 49 → 48 → 46 Above Exoo 43).
    Tracks the tightening of the classical R(5, 5) window down to [43, 46]—only 4 candidate values left! -/
def pareto_pred (x y : ℝ) : Prop :=
  (0 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∀ (n : ℕ) (w u : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ 1) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (u i) ^ 2) ≤ (1 : ℝ) + (x - (0 : ℝ)) + (y - (0 : ℝ))

theorem target_point : pareto_pred (2024) (46) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n w u h hw
  calc
    _ ≤ ∑ i : Fin n, w i := by
      apply Finset.sum_le_sum
      intro i _
      have hs : (u i)^2 ≤ 1 := by
        simpa only [one_pow] using (sq_le_sq₀ (h i).2.1 zero_le_one).mpr (h i).2.2
      exact mul_le_of_le_one_right (h i).1 hs
    _ = 1 := hw
    _ ≤ _ := by norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
