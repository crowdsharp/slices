import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-bhatia-davis-skew-var-3-19` — Probability & Concentration · Bhatia–Davis Variance):
    Bhatia–Davis Exact Mean-Zero Variance Proxy on Asymmetric Interval [−3, 19].
    Bhatia–Davis (2000) exact second-moment bound for mean-zero random variables supported in [−3, 19]: sharp constant a·b = 57 vs. symmetric L∞ envelope b² = 361. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (-(3 : ℝ)) ≤ x i ∧ x i ≤ (19 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (57 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x hr hw hx
  have hp (i : Fin n) : w i*(x i)^2 ≤ (19 - 3 : ℝ)*(w i*x i) + (3*19 : ℝ)*w i := by
    obtain ⟨hi, hl, hu⟩ := hr i
    have h := mul_nonneg hi (mul_nonneg (show (0 : ℝ) ≤ x i+3 by linarith only [hl])
      (sub_nonneg.mpr hu))
    nlinarith only [h]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hw, mul_zero, mul_one, zero_add] at hs
  norm_num at hs
  exact hs

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (57 : ℝ) ≤ C := by
  let w : Fin 2 → ℝ := ![(19 : ℝ)/22, (3 : ℝ)/22]
  let x : Fin 2 → ℝ := ![-(3 : ℝ), 19]
  have hs := h.2 2 w x (by intro i; fin_cases i <;> norm_num [w,x])
    (by norm_num [w,Fin.sum_univ_two]) (by norm_num [w,x,Fin.sum_univ_two])
  norm_num [w,x,Fin.sum_univ_two] at hs
  exact hs
end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
