import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Partial Mertens product benchmark at `N = 100`: `log 100 * ∏_{p ≤ 100} (1 - 1/p) ≤ C` (`C = 0.56`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let N : ℕ := 100
  Real.log (N : ℝ) * (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) ≤ C

end SharpBounds

namespace SharpBounds

private def primesTo100 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
private theorem primeSet100 : (Finset.Icc 1 100).filter Nat.Prime = primesTo100 := by decide
private theorem log100Upper : Real.log 100 ≤ (4605170185988091369:ℝ)/10^18 := by
  have h2 := Real.log_div_le_sum_range_add (x := (1:ℝ)/3) (by norm_num) (by norm_num) 24
  have h25 := Real.log_div_le_sum_range_add (x := (9:ℝ)/41) (by norm_num) (by norm_num) 21
  rw [show (1+(1:ℝ)/3)/(1-(1:ℝ)/3) = 2 by norm_num] at h2
  rw [show (1+(9:ℝ)/41)/(1-(9:ℝ)/41) = (25:ℝ)/16 by norm_num] at h25
  norm_num [Finset.sum_range_succ] at h2 h25
  rw [show (100:ℝ) = 2^6*(25/16) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  linarith only [h2,h25]

private theorem productValue : (∏ p ∈ primesTo100, (1 - (1:ℝ)/(p:ℝ))) = 337785458319471925002240000/2807455661493975149742813527 := by
  norm_num [primesTo100,Finset.prod_insert]

theorem target_bound : target_pred (554081598954041/1000000000000000) := by
  unfold target_pred
  dsimp only
  rw [primeSet100,productValue]
  exact (mul_le_mul_of_nonneg_right log100Upper (by norm_num)).trans (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
