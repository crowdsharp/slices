import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (m_max var_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w12-bhatia-davis-range-vs-variance-mean-10`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w12-bhatia-davis-range-vs-variance-mean-10`): Support upper bound `m_max` (larger dynamic range `[0, m_max]` above mean `10`)
    vs. sharp Bhatia–Davis variance ceiling `var_c` (smaller dispersion bound). -/
def pareto_pred (m_max var_c : ℝ) : Prop :=
  ((10 : ℝ) < m_max) ∧ 0 < var_c ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ m_max) →
    (∑ i : Fin n, w i) = 1 → (∑ i : Fin n, w i * x i) = (10 : ℝ) →
    (∑ i : Fin n, w i * (x i - (10 : ℝ)) ^ 2) ≤ var_c

theorem target_point : pareto_pred (20) (100) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n w v h hw hv
  have hvar : (∑ i : Fin n, w i * (v i - (10 : ℝ))^2) ≤
      (0 : ℝ) * (∑ i : Fin n, w i * v i) +
      (100 : ℝ) * (∑ i : Fin n, w i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hwi, hvi, hupper⟩ := h i
    have hp := mul_nonneg hwi (mul_nonneg hvi (sub_nonneg.mpr hupper))
    nlinarith only [hp]
  rw [hw, hv] at hvar
  norm_num at hvar ⊢
  exact hvar

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
