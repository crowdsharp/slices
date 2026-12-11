import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Explicit π(100) vs. Mertens Product Trade-off Frontier (c₁, c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  c1 ≤ (((Finset.Icc 1 100).filter Nat.Prime).card : ℝ) ∧ Real.log 100 * (∏ p ∈ (Finset.Icc 1 100).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) ≤ c2

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private theorem log100Upper : Real.log 100 ≤ (4605170185988091369:ℝ)/10^18 := by
  have h2 := Real.log_div_le_sum_range_add (x := (1:ℝ)/3) (by norm_num) (by norm_num) 24
  have h25 := Real.log_div_le_sum_range_add (x := (9:ℝ)/41) (by norm_num) (by norm_num) 21
  rw [show (1+(1:ℝ)/3)/(1-(1:ℝ)/3) = 2 by norm_num] at h2
  rw [show (1+(9:ℝ)/41)/(1-(9:ℝ)/41) = (25:ℝ)/16 by norm_num] at h25
  norm_num [Finset.sum_range_succ] at h2 h25
  rw [show (100:ℝ) = 2^6*(25/16) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  linarith only [h2,h25]

theorem target_point : pareto_pred (25) (554081598954041/1000000000000000) := by
  let P : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
  have hp : (Finset.Icc 1 100).filter Nat.Prime = P := by decide
  have hc : P.card = 25 := by decide
  unfold pareto_pred
  rw [hp,hc]
  refine ⟨le_rfl,?_⟩
  have he : (∏ p ∈ P, (1-(1:ℝ)/(p:ℝ))) = (337785458319471925002240000/2807455661493975149742813527:ℝ) := by
    norm_num [P,Finset.prod_insert]
  rw [he]
  exact (mul_le_mul_of_nonneg_right log100Upper (by norm_num)).trans (by norm_num)

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
