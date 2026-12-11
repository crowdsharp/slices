import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat

open Classical

namespace SharpBounds

/-- Brun–Titchmarsh constant check at `q = 3, a = 1, x = 100`: `π(100; 3, 1) ≤ C * 100 / (φ(3) * log(100/3))` (`C = 2`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧ let x : ℕ := 100
  let q : ℕ := 3
  (((Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ p % q = 1)).card : ℝ) ≤ C * (x : ℝ) / ((Nat.totient q : ℝ) * Real.log ((x : ℝ) / (q : ℝ)))

end SharpBounds

namespace SharpBounds
private theorem log100Upper : Real.log 100 ≤ (4605170185988091369:ℝ)/10^18 := by
  have h2 := Real.log_div_le_sum_range_add (x := (1:ℝ)/3) (by norm_num) (by norm_num) 24
  have h25 := Real.log_div_le_sum_range_add (x := (9:ℝ)/41) (by norm_num) (by norm_num) 21
  rw [show (1+(1:ℝ)/3)/(1-(1:ℝ)/3) = 2 by norm_num] at h2
  rw [show (1+(9:ℝ)/41)/(1-(9:ℝ)/41) = (25:ℝ)/16 by norm_num] at h25
  norm_num [Finset.sum_range_succ] at h2 h25
  rw [show (100:ℝ) = 2^6*(25/16) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
  linarith only [h2,h25]

private theorem logRatioUpper : Real.log (100/3) ≤ (3506557897321:ℝ)/10^12 := by
  have h3 := Real.sum_range_le_log_div (x := (1:ℝ)/2) (by norm_num) (by norm_num) 24
  rw [show (1+(1:ℝ)/2)/(1-(1:ℝ)/2) = 3 by norm_num] at h3
  norm_num [Finset.sum_range_succ] at h3
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith only [log100Upper,h3]

theorem target_bound : target_pred (771442737411/1000000000000) := by
  refine ⟨by norm_num,?_⟩
  dsimp only
  rw [show ((Finset.Icc 1 100).filter (fun p => Nat.Prime p ∧ p%3=1)).card = 11 by decide,
    show Nat.totient 3 = 2 by decide]
  change (11:ℝ) ≤ (771442737411/1000000000000)*100/(2*Real.log (100/3))
  have hpos : (0:ℝ) < 2*Real.log (100/3) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact (le_div_iff₀ hpos).mpr (by linarith only [logRatioUpper])

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
