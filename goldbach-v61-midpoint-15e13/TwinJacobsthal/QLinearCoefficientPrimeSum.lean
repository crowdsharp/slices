import TwinJacobsthal.QLogMomentFactors

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

/-- The convergent prime sum in the exact formula for the linear Q coefficient. -/
def qPrimeLogSum : ℝ := ∑' n : ℕ, qPrimeLogTerm n

theorem qLogMomentPrimeFactor_hasProd :
    HasProd qLogMomentPrimeFactor
      ((kernelLogMoment qContourNormalized 0, kernelLogMoment qContourNormalized 1) :
        TrivSqZeroExt ℝ ℝ) := by
  have hp := logMomentLift_eulerProduct qContourNormalized qContourNormalized_zero
    qContourNormalized_one (fun h => qContourNormalized_mul h)
    qContourNormalized_norm_summable (qContourLogTerm_norm_summable (k:=1) (by decide))
  simp only [qLogMomentLift_prime_sum (Subtype.property _)] at hp
  change HasProd (qLogMomentPrimeFactor ∘ Subtype.val : {n : ℕ // n.Prime} →
    TrivSqZeroExt ℝ ℝ) _ at hp
  have h := hasProd_subtype_iff_mulIndicator.mp hp
  convert h using 1
  funext n
  by_cases hn : n.Prime
  · exact (Set.mulIndicator_of_mem (s:={m : ℕ | m.Prime}) hn qLogMomentPrimeFactor).symm
  · rw [qLogMomentPrimeFactor_of_not_prime hn]
    exact (Set.mulIndicator_of_not_mem (s:={m : ℕ | m.Prime}) hn qLogMomentPrimeFactor).symm

theorem qLogMomentPartialProduct_tendsto :
    Tendsto (fun N => -qLeadingPartialProduct N*qPrimeLogPartial N) atTop
      (𝓝 (kernelLogMoment qContourNormalized 1)) := by
  have h := TrivSqZeroExt.continuous_snd.tendsto
    ((kernelLogMoment qContourNormalized 0, kernelLogMoment qContourNormalized 1) :
      TrivSqZeroExt ℝ ℝ)
  simpa only [Function.comp_def, qLogMomentPrimeFactor_prod, TrivSqZeroExt.snd_mk] using
    h.comp qLogMomentPrimeFactor_hasProd.tendsto_prod_nat

theorem qPrimeLogPartial_tendsto_moment :
    Tendsto qPrimeLogPartial atTop
      (𝓝 (-kernelLogMoment qContourNormalized 1/(9*qContourLeadingCoefficient))) := by
  have h0 : (9:ℝ)*qContourLeadingCoefficient≠0 :=
    ne_of_gt (mul_pos (by norm_num) qContourLeadingCoefficient_positive)
  have h := qLogMomentPartialProduct_tendsto.neg.div qLeadingPartialProduct_tendsto h0
  convert h using 1
  funext N
  have hN := ne_of_gt (qLeadingPartialProduct_pos N)
  dsimp
  field_simp

theorem qPrimeLogTerm_hasSum_moment :
    HasSum qPrimeLogTerm
      (-kernelLogMoment qContourNormalized 1/(9*qContourLeadingCoefficient)) :=
  (hasSum_iff_tendsto_nat_of_nonneg qPrimeLogTerm_nonneg _).mpr qPrimeLogPartial_tendsto_moment

theorem qPrimeLogTerm_summable : Summable qPrimeLogTerm :=
  qPrimeLogTerm_hasSum_moment.summable

theorem qPrimeLogSum_nonneg : 0≤qPrimeLogSum :=
  tsum_nonneg qPrimeLogTerm_nonneg

theorem qPrimeLogPartial_tendsto : Tendsto qPrimeLogPartial atTop (𝓝 qPrimeLogSum) :=
  qPrimeLogTerm_summable.hasSum.tendsto_sum_nat

/-- The first logarithmic moment is exactly a positive prime sum times minus the mass. -/
theorem qContour_first_log_moment :
    kernelLogMoment qContourNormalized 1 =
      -(9*qContourLeadingCoefficient)*qPrimeLogSum := by
  have h := qPrimeLogTerm_hasSum_moment.tsum_eq
  change qPrimeLogSum = _ at h
  have h0 : (9:ℝ)*qContourLeadingCoefficient≠0 :=
    ne_of_gt (mul_pos (by norm_num) qContourLeadingCoefficient_positive)
  have he := (eq_div_iff h0).mp h
  nlinarith

/-- Exact prime-sum formula for the coefficient defined by the contour expansion. -/
theorem qContourLinearCoefficient_prime_sum :
    qContourLinearCoefficient =
      qContourLeadingCoefficient*(6*sixWheelEulerConstant-1+qPrimeLogSum) := by
  rw [qContourLinearCoefficient, qContour_first_log_moment]
  have h : kernelLogMoment qContourNormalized 0=9*qContourLeadingCoefficient := by
    rw [qContourLeadingCoefficient]
    ring
  rw [h]
  ring

end
end TwinJacobsthal
