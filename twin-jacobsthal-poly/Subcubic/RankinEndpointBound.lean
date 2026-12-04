import Subcubic.RankinOddRemainder
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Complex.ExponentialBounds

/-! Convex endpoint control for the V=5 Rankin exponent and the resulting
uniform bound on the actual lower-sieve remainder. -/
namespace Subcubic
open Oppermann Set MeasureTheory
open scoped BigOperators

theorem rankin_cutoff_log_gt_five : (5 : ℝ) < Real.log 100000 := by
  have hm := Real.log_le_log (by norm_num : (0 : ℝ)<2^10)
    (by norm_num : (2 : ℝ)^10 ≤ 100000)
  rw [Real.log_pow] at hm
  have hl := Real.log_two_gt_d9
  norm_num at hm
  linarith

noncomputable def rankinLogDeriv (s u : ℝ) : ℝ :=
  -s/5 + Real.exp (u/5)/u + Real.exp (u/5)/(Real.log 100000)^3

noncomputable def rankinLogSecond (u : ℝ) : ℝ :=
  Real.exp (u/5)*((u/5-1)/u^2 + 1/(5*(Real.log 100000)^3))

theorem rankinLogBound_hasDerivAt (s : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (rankinLogBound s) (rankinLogDeriv s u) u := by
  have ha : 0 < Real.log 100000 := by linarith [rankin_cutoff_log_gt_five]
  have hc : ContinuousOn (fun v : ℝ => Real.exp (v/5)/v)
      (uIcc (Real.log 100000) u) := by
    apply (Real.continuous_exp.comp (continuous_id.div_const 5)).continuousOn.div continuousOn_id
    intro v hv
    change v ≠ 0
    exact (lt_of_lt_of_le (lt_min ha hu) hv.1).ne'
  have hm : StronglyMeasurable (fun v : ℝ => Real.exp (v/5)/v) :=
    ((Real.measurable_exp.comp (measurable_id.div_const 5)).div measurable_id).stronglyMeasurable
  have hd := intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
    hm.stronglyMeasurableAtFilter
    (((Real.continuous_exp.comp (continuous_id.div_const 5)).continuousAt).div
      continuousAt_id hu.ne')
  have he := ((hasDerivAt_id u).div_const 5).exp
  convert ((((hasDerivAt_id u).const_mul (-s/5)).add_const rankinPrimePrefix).add hd).add
    ((he.const_mul 5).div_const ((Real.log 100000)^3)) using 1
  dsimp [rankinLogBound, rankinLogDeriv]
  ring

theorem rankinLogDeriv_hasDerivAt (s : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (rankinLogDeriv s) (rankinLogSecond u) u := by
  have he := ((hasDerivAt_id u).div_const 5).exp
  convert ((hasDerivAt_const u (-s/5)).add (he.div (hasDerivAt_id u) hu.ne')).add
    (he.div_const ((Real.log 100000)^3)) using 1
  dsimp [rankinLogDeriv, rankinLogSecond]
  field_simp
  ring

theorem rankinLogSecond_pos {u : ℝ} (hu : 5 ≤ u) : 0 < rankinLogSecond u := by
  unfold rankinLogSecond
  apply mul_pos (Real.exp_pos _)
  apply add_pos_of_nonneg_of_pos
  · exact div_nonneg (by linarith) (sq_nonneg u)
  · exact one_div_pos.mpr (mul_pos (by norm_num)
      (pow_pos (by linarith [rankin_cutoff_log_gt_five] : 0 < Real.log 100000) 3))

theorem rankinLogBound_convex (s : ℝ) : ConvexOn ℝ (Ici 5) (rankinLogBound s) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 5)
    (f' := rankinLogDeriv s) (f'' := rankinLogSecond)
  · intro u hu
    exact (rankinLogBound_hasDerivAt s (by linarith [mem_Ici.mp hu])).continuousAt.continuousWithinAt
  · intro u hu
    have h := interior_subset hu
    exact (rankinLogBound_hasDerivAt s (by linarith [mem_Ici.mp h])).hasDerivWithinAt
  · intro u hu
    have h := interior_subset hu
    exact (rankinLogDeriv_hasDerivAt s (by linarith [mem_Ici.mp h])).hasDerivWithinAt
  · intro u hu
    exact (rankinLogSecond_pos (interior_subset hu)).le

theorem rankinLogBound_le_max (s : ℝ) {u₀ u u₁ : ℝ}
    (hlo : 5 ≤ u₀) (hu₀ : u₀ ≤ u) (hu₁ : u ≤ u₁) :
    rankinLogBound s u ≤ max (rankinLogBound s u₀) (rankinLogBound s u₁) :=
  (rankinLogBound_convex s).le_max_of_mem_Icc hlo (hlo.trans (hu₀.trans hu₁)) ⟨hu₀, hu₁⟩

theorem oddBoard_rankin_remainder_endpoints (hprime : ReciprocalPrimeInput)
    (m K : ℕ) {z₀ z z₁ s : ℝ} (hz₀ : 100000 ≤ z₀)
    (hlo : z₀ ≤ z) (hhi : z ≤ z₁) (hs : 0 < s) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z (z^s),
      |basicRemainder (oddBoard m K) d|) <
      z^s*Real.exp (max (rankinLogBound s (Real.log z₀))
        (rankinLogBound s (Real.log z₁))) := by
  have hz0 : 0 < z₀ := by linarith
  have hz : 0 < z := hz0.trans_le hlo
  have hlog : 5 ≤ Real.log z₀ := rankin_cutoff_log_gt_five.le.trans
    (Real.log_le_log (by norm_num) hz₀)
  have hm := rankinLogBound_le_max s hlog (Real.log_le_log hz0 hlo) (Real.log_le_log hz hhi)
  exact (oddBoard_rankin_remainder_pointwise hprime m K (hz₀.trans hlo) hs).trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm) (Real.rpow_nonneg hz.le _))

end Subcubic
