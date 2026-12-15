import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w12-bhatia-davis-range-vs-variance-mean-38`): Support upper bound `m_max` (larger dynamic range `[0, m_max]` above mean `38`)
    vs. sharp Bhatia–Davis variance ceiling `var_c` (smaller dispersion bound). -/
def pareto_pred (m_max var_c : ℝ) : Prop :=
  ((38 : ℝ) < m_max) ∧ 0 < var_c ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ m_max) →
    (∑ i : Fin n, w i) = 1 → (∑ i : Fin n, w i * x i) = (38 : ℝ) →
    (∑ i : Fin n, w i * (x i - (38 : ℝ)) ^ 2) ≤ var_c

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem exact_variance_frontier (M V : ℝ) :
    pareto_pred M V ↔ (38 : ℝ) < M ∧ 0 < V ∧ (38 : ℝ) * (M - 38) ≤ V := by
  constructor
  · rintro ⟨hM, hV, h⟩
    refine ⟨hM, hV, ?_⟩
    have hm : 0 < M := by linarith
    have h0 : 0 ≤ (38 : ℝ) / M := div_nonneg (by norm_num) hm.le
    have h1 : (38 : ℝ) / M ≤ 1 := (div_le_one hm).2 hM.le
    let w : Fin 2 → ℝ := ![1 - (38 : ℝ) / M, (38 : ℝ) / M]
    let x : Fin 2 → ℝ := ![0, M]
    have hr : ∀ i, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ M := by
      intro i
      fin_cases i <;> simp [w, x, h0, sub_nonneg.mpr h1, hm.le]
    have hw : (∑ i, w i) = 1 := by
      simp [w, Fin.sum_univ_two]
    have hx : (∑ i, w i * x i) = (38 : ℝ) := by
      simp [w, x, Fin.sum_univ_two, div_mul_cancel₀ _ hm.ne']
    have hv := h 2 w x hr hw hx
    have hvar : (∑ i, w i * (x i - (38 : ℝ)) ^ 2) = (38 : ℝ) * (M - 38) := by
      simp [w, x, Fin.sum_univ_two]
      field_simp [hm.ne'] <;> ring
    rwa [hvar] at hv
  · rintro ⟨hM, hV, h⟩
    refine ⟨hM, hV, ?_⟩
    intro n w x hr hw hx
    have hpoint (i : Fin n) :
        w i * (x i - (38 : ℝ)) ^ 2 ≤
          (M - 2*38) * (w i * x i) + (38 : ℝ)^2 * w i := by
      obtain ⟨hwi, hxi, hiM⟩ := hr i
      have hprod := mul_nonneg hwi (mul_nonneg hxi (sub_nonneg.mpr hiM))
      nlinarith only [hprod]
    have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpoint i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hx] at hs
    calc
      _ ≤ (M - 2*38) * 38 + (38 : ℝ)^2 * 1 := hs
      _ = (38 : ℝ) * (M - 38) := by ring
      _ ≤ V := h

theorem target_point : pareto_pred (155/4) (57/2) := by
  rw [exact_variance_frontier]
  norm_num

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
