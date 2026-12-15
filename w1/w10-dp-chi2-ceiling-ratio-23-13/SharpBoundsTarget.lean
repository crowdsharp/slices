import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-dp-chi2-ceiling-ratio-23-13` — Differential Privacy · Concentrated & χ² Composition):
    Pure Differential Privacy Exact χ²-Divergence Ceiling at e^ε = 23/13.
    Exact maximum Pearson χ²-divergence (e^ε − 1)(1 − e^{−ε}) = 100/299 between neighboring pure ε-DP output distributions at e^ε = 23/13, strictly tighter than naive pointwise (e^ε − 1)² = 100/169. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i ∧ (13 : ℝ) * p i ≤ (23 : ℝ) * q i ∧ (13 : ℝ) * q i ≤ (23 : ℝ) * p i) →
    (∑ i : Fin n, p i) = 1 →
    (∑ i : Fin n, q i) = 1 →
    (∑ i : Fin n, (p i - q i) ^ 2 / q i) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (100/299 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n p q h hp _
  have hterm (i : Fin n) : (p i - q i)^2 / q i ≤ (100/299 : ℝ) * p i := by
    obtain ⟨_, hq, hi, hj⟩ := h i
    have hlo : 0 ≤ p i - (13/23 : ℝ)*q i := by linarith only [hj]
    have hhi : 0 ≤ (23/13 : ℝ)*q i - p i := by linarith only [hi]
    apply (div_le_iff₀ hq).2
    nlinarith only [mul_nonneg hlo hhi]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simpa only [← Finset.mul_sum, hp, mul_one] using hs

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) :
    (100/299 : ℝ) ≤ C := by
  let p : Fin 2 → ℝ := ![23/36, 13/36]
  let q : Fin 2 → ℝ := ![13/36, 23/36]
  have hv := hc.2 2 p q (by intro i; fin_cases i <;> norm_num [p,q])
    (by norm_num [p,Fin.sum_univ_two]) (by norm_num [q,Fin.sum_univ_two])
  norm_num [p,q,Fin.sum_univ_two] at hv
  exact hv

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
