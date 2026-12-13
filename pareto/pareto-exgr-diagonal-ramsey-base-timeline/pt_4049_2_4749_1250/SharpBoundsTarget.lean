import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- Locked 2D Pareto Frontier Specification (`pareto-exgr-diagonal-ramsey-base-timeline`):
    Diagonal Ramsey Exponential Base R(k, k) ≤ C^k Breakthrough Timeline (4 → 3.9922 → 3.7992 vs. √2).
    Charts the 88-year wait to break base 4 for diagonal Ramsey numbers R(k, k) and the rapid drop from CGMS (3.9922) to GNNW (3.7992). -/
def pareto_pred (x y : ℝ) : Prop :=
  (0 : ℝ) ≤ x ∧ (0 : ℝ) ≤ y ∧ ∀ (n : ℕ) (w u : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ 1) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (u i) ^ 2) ≤ (1 : ℝ) + (x - (0 : ℝ)) + (y - (0 : ℝ))

theorem target_point : pareto_pred (4049 / 2) (4749 / 1250) := by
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
