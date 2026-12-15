import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (m_max var_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w12-bhatia-davis-range-vs-variance-mean-76`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w12-bhatia-davis-range-vs-variance-mean-76`): Support upper bound `m_max` (larger dynamic range `[0, m_max]` above mean `76`)
    vs. sharp Bhatia–Davis variance ceiling `var_c` (smaller dispersion bound). -/
def pareto_pred (m_max var_c : ℝ) : Prop :=
  ((76 : ℝ) < m_max) ∧ 0 < var_c ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ m_max) →
    (∑ i : Fin n, w i) = 1 → (∑ i : Fin n, w i * x i) = (76 : ℝ) →
    (∑ i : Fin n, w i * (x i - (76 : ℝ)) ^ 2) ≤ var_c

theorem target_point : pareto_pred (77) (76) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n w x hw hmass hmean
  have hp : ∀ i : Fin n, w i * (x i - 76) ^ 2 ≤
      w i * ((-75 : ℝ) * x i + 5776) := by
    intro i
    obtain ⟨hwi, hxi, hxM⟩ := hw i
    apply mul_le_mul_of_nonneg_left _ hwi
    nlinarith only [mul_nonneg hxi (sub_nonneg.mpr hxM)]
  refine (Finset.sum_le_sum (fun i _ => hp i)).trans ?_
  have hlin (i : Fin n) : w i * ((-75 : ℝ) * x i + 5776) =
      (-75 : ℝ) * (w i * x i) + (5776 : ℝ) * w i := by ring
  simp only [hlin, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hmean]
  norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
