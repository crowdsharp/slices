import TwinJacobsthal.GLogMomentFactors

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

/-- The convergent prime sum in the exact formula for the logarithmic G coefficient. -/
def gPrimeLogSum : ℝ := ∑' n : ℕ, gPrimeLogTerm n

theorem gLogMomentPrimeFactor_hasProd :
    HasProd gLogMomentPrimeFactor
      ((kernelLogMoment gContourCorrection 0, kernelLogMoment gContourCorrection 1) :
        TrivSqZeroExt ℝ ℝ) := by
  have hp := logMomentLift_eulerProduct gContourCorrection (by simp : gContourCorrection 0=0)
    gContourCorrection_one (fun h => gContourCorrection_multiplicative.map_mul_of_coprime h)
    gContourCorrection_norm_summable (gContourLogTerm_norm_summable (k:=1) (by decide))
  simp only [gLogMomentLift_prime_sum (Subtype.property _)] at hp
  change HasProd (gLogMomentPrimeFactor ∘ Subtype.val : {n : ℕ // n.Prime} →
    TrivSqZeroExt ℝ ℝ) _ at hp
  have h := hasProd_subtype_iff_mulIndicator.mp hp
  convert h using 1
  funext n
  by_cases hn : n.Prime
  · exact (Set.mulIndicator_of_mem (s:={m : ℕ | m.Prime}) hn gLogMomentPrimeFactor).symm
  · rw [gLogMomentPrimeFactor_of_not_prime hn]
    exact (Set.mulIndicator_of_not_mem (s:={m : ℕ | m.Prime}) hn gLogMomentPrimeFactor).symm

theorem gLogMomentPartialProduct_tendsto :
    Tendsto (fun N => -gLeadingPartialProduct N*gPrimeLogPartial N) atTop
      (𝓝 (kernelLogMoment gContourCorrection 1)) := by
  have h := TrivSqZeroExt.continuous_snd.tendsto
    ((kernelLogMoment gContourCorrection 0, kernelLogMoment gContourCorrection 1) :
      TrivSqZeroExt ℝ ℝ)
  simpa only [Function.comp_def, gLogMomentPrimeFactor_prod, TrivSqZeroExt.snd_mk] using
    h.comp gLogMomentPrimeFactor_hasProd.tendsto_prod_nat

theorem gPrimeLogPartial_tendsto_moment :
    Tendsto gPrimeLogPartial atTop
      (𝓝 (-kernelLogMoment gContourCorrection 1/(18*gContourLeadingCoefficient))) := by
  have h0 : (18:ℝ)*gContourLeadingCoefficient≠0 :=
    ne_of_gt (mul_pos (by norm_num) gContourLeadingCoefficient_pos)
  have h := gLogMomentPartialProduct_tendsto.neg.div gLeadingPartialProduct_tendsto h0
  convert h using 1
  funext N
  have hN := ne_of_gt (gLeadingPartialProduct_pos N)
  dsimp
  field_simp

theorem gPrimeLogTerm_hasSum_moment :
    HasSum gPrimeLogTerm
      (-kernelLogMoment gContourCorrection 1/(18*gContourLeadingCoefficient)) :=
  (hasSum_iff_tendsto_nat_of_nonneg gPrimeLogTerm_nonneg _).mpr gPrimeLogPartial_tendsto_moment

theorem gPrimeLogTerm_summable : Summable gPrimeLogTerm :=
  gPrimeLogTerm_hasSum_moment.summable

theorem gPrimeLogSum_nonneg : 0≤gPrimeLogSum :=
  tsum_nonneg gPrimeLogTerm_nonneg

theorem gPrimeLogPartial_tendsto : Tendsto gPrimeLogPartial atTop (𝓝 gPrimeLogSum) :=
  gPrimeLogTerm_summable.hasSum.tendsto_sum_nat

/-- The first logarithmic moment is exactly a positive prime sum times minus the mass. -/
theorem gContour_first_log_moment :
    kernelLogMoment gContourCorrection 1 =
      -(18*gContourLeadingCoefficient)*gPrimeLogSum := by
  have h := gPrimeLogTerm_hasSum_moment.tsum_eq
  change gPrimeLogSum = _ at h
  have h0 : (18:ℝ)*gContourLeadingCoefficient≠0 :=
    ne_of_gt (mul_pos (by norm_num) gContourLeadingCoefficient_pos)
  have he := (eq_div_iff h0).mp h
  nlinarith

/-- Exact prime-sum formula for the logarithmic coefficient defined by the contour expansion. -/
theorem gContourLogCoefficient_prime_sum :
    gContourLogCoefficient =
      gContourLeadingCoefficient*(12*sixWheelEulerConstant+2*gPrimeLogSum) := by
  rw [gContourLogCoefficient, gContour_first_log_moment]
  have h : kernelLogMoment gContourCorrection 0=18*gContourLeadingCoefficient := by
    rw [gContourLeadingCoefficient]
    ring
  rw [h]
  ring

end
end TwinJacobsthal
