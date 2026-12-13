import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Chebyshev First Function ϑ(10) Lower Bound (N = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 10), Real.log (p : ℝ)

end SharpBounds

namespace SharpBounds

private def primeFactor (n : ℕ) : ℕ := if n.Prime then n else 1

private def primeProduct (n : ℕ) : ℕ := ∏ p ∈ Finset.Icc 1 n, primeFactor p

private theorem productStep (n : ℕ) :
    primeProduct (n+1) = primeProduct n * primeFactor (n+1) :=
  Finset.prod_Icc_succ_top (by omega) _

private theorem product0 : primeProduct 0 = 1 := by simp [primeProduct]

private theorem thetaAsLog (N : ℕ) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 N), Real.log (p : ℝ)) =
      Real.log (primeProduct N : ℝ) := by
  have hp : primeProduct N = ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p := by
    simp [primeProduct, Finset.prod_filter, primeFactor]
  rw [hp, Nat.cast_prod]
  symm
  apply Real.log_prod
  intro p hp'
  exact_mod_cast (Finset.mem_filter.mp hp').2.ne_zero

private noncomputable def expansion (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 10, t ^ (2*i+1) / (2*(i:ℝ)+1)

private theorem logLower (m j : ℕ) (t L : ℝ) (h0 : 0 ≤ t) (h1 : t < 1)
    (hfac : (2:ℝ)^j * ((1+t)/(1-t)) ≤ (m:ℝ))
    (hnum : L ≤ j * (0.6931471803:ℝ) + 2*expansion t) :
    L ≤ Real.log (m:ℝ) := by
  have hL := Real.sum_range_le_log_div h0 h1 10
  push_cast at hL
  have jL := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  have ht : 0 < (1+t)/(1-t) := div_pos (by linarith) (by linarith)
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^j * ((1+t)/(1-t))) hfac
  rw [Real.log_mul (by positivity) ht.ne', Real.log_pow] at hlog
  unfold expansion at hnum
  linarith only [hL,jL,hnum,hlog]

private theorem product10 : primeProduct 10 = 210 := by
  rw [productStep (9 : ℕ), productStep (8 : ℕ), productStep (7 : ℕ), productStep (6 : ℕ), productStep (5 : ℕ), productStep (4 : ℕ), productStep (3 : ℕ), productStep (2 : ℕ), productStep (1 : ℕ), productStep (0 : ℕ), product0]
  norm_num [primeFactor]

private theorem thetaLower :
    (16709711/3125000 : ℝ) ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 10), Real.log (p : ℝ) := by
  rw [thetaAsLog, product10]
  apply logLower 210 7 (48520710059/200000000000 : ℝ) (16709711/3125000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

theorem target_bound : target_pred (16709711/3125000 : ℝ) := thetaLower

end SharpBounds

#print axioms SharpBounds.target_bound
