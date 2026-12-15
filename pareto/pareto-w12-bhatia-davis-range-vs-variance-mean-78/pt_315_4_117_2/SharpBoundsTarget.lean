import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w12-bhatia-davis-range-vs-variance-mean-78`): Support upper bound `m_max` (larger dynamic range `[0, m_max]` above mean `78`)
    vs. sharp Bhatia–Davis variance ceiling `var_c` (smaller dispersion bound). -/
def pareto_pred (m_max var_c : ℝ) : Prop :=
  ((78 : ℝ) < m_max) ∧ 0 < var_c ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ m_max) →
    (∑ i : Fin n, w i) = 1 → (∑ i : Fin n, w i * x i) = (78 : ℝ) →
    (∑ i : Fin n, w i * (x i - (78 : ℝ)) ^ 2) ≤ var_c

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (315/4) (117/2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n w x hx hmass hmean
  have hterm (i : Fin n) :
      w i * (x i - (78 : ℝ))^2 ≤ (-309/4 : ℝ) * (w i * x i) + (6084 : ℝ) * w i := by
    obtain ⟨hw, hxlo, hxhi⟩ := hx i
    have hz := mul_nonneg hw (mul_nonneg hxlo (sub_nonneg.mpr hxhi))
    nlinarith only [hz]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hmean, mul_one] at hsum
  norm_num at hsum ⊢
  exact hsum

theorem lower_bound_for_any_valid_variance (C : ℝ) (h : pareto_pred (315/4) C) : (117/2 : ℝ) ≤ C := by
  let w : Fin 2 → ℝ := ![1/105, 104/105]
  let x : Fin 2 → ℝ := ![0, 315/4]
  have hv := h.2.2 2 w x (by intro i; fin_cases i <;> norm_num [w,x])
    (by norm_num [w,Fin.sum_univ_two]) (by norm_num [w,x,Fin.sum_univ_two])
  norm_num [w,x,Fin.sum_univ_two] at hv
  exact hv

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.lower_bound_for_any_valid_variance
