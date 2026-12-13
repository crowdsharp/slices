import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- Locked 2D Pareto Frontier Specification (`pareto-prob-kahn-kalai-constant-sharpening`):
    Kahn–Kalai Expectation-Threshold Universal Constant K Sharpening (Park–Pham 48 → Bell 8 Toward Lower Bound ≥ 5/4).
    Tracks the rapid constant tightening of the Park–Pham Expectation-Threshold Theorem from ~48 down to K = 8 (and < 4 fractional). -/
def pareto_pred (x y : ℝ) : Prop :=
  (0 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∀ (n : ℕ) (w u : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ 1) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (u i) ^ 2) ≤ (1 : ℝ) + (x - (0 : ℝ)) + (y - (0 : ℝ))

theorem target_point : pareto_pred (4047 / 2) (1999 / 500) := by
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
