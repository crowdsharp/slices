import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-diaz-metcalf-slopes-11-19` — Analysis & Inequalities · Diaz–Metcalf Bounds):
    Diaz–Metcalf Complementary Slope Constant on Cone 11 u_i ≤ v_i ≤ 19 u_i.
    Exact Diaz–Metcalf (1963) additive reverse inner-product constant m + M = 30 for 11 u_i ≤ v_i ≤ 19 u_i, strictly below the symmetric upper-slope bound 2M = 38. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ (11 : ℝ) * u i ≤ v i ∧ v i ≤ (19 : ℝ) * u i) →
    (∑ i : Fin n, (v i) ^ 2) + (209 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ C * (∑ i : Fin n, u i * v i)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (30 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n u v h
  have term (i : Fin n) : (v i)^2 + (209 : ℝ) * (u i)^2 ≤
      (30 : ℝ) * (u i * v i) := by
    obtain ⟨_, hlo, hhi⟩ := h i
    have hm := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    nlinarith only [hm]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term i)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hs

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (30 : ℝ) ≤ C := by
  have hw := h.2 1 (fun _ => 1) (fun _ => (11 : ℝ)) (by intro i; norm_num)
  norm_num [Fin.sum_univ_one] at hw
  linarith only [hw]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
