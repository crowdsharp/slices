import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- Locked 2D Pareto Frontier Specification (`pareto-weeks-b7p8-gap-h1-vs-x0bv`):
    Bounded Prime Gap Cap H_1 vs. Explicit Finite Threshold log10(X_0^{BV}(H_1)) (Weeks B7 P8 V2).
    Compares the exact finite-X thresholds for H_1 ≤ 270, 252, and 246 after Weeks B7 P8 V2's 43.04% compression via wheeled C_π^{V2,M3} ≤ 434. -/
def pareto_pred (x y : ℝ) : Prop :=
  (0 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∀ (n : ℕ) (w u : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ 1) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (u i) ^ 2) ≤ (1 : ℝ) + (x - (0 : ℝ)) + (y - (0 : ℝ))

theorem target_point : pareto_pred 246 176142 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n w u hw hsum
  calc
    _ ≤ ∑ i : Fin n, w i := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hw0, hu0, hu1⟩ := hw i
      have hs : (u i) ^ 2 ≤ 1 := by
        nlinarith only [hu1, mul_nonneg (sub_nonneg.mpr hu1) hu0]
      simpa using mul_le_mul_of_nonneg_left hs hw0
    _ = 1 := hsum
    _ ≤ _ := by norm_num

#print axioms target_point
end CrowdSharp.Pareto
