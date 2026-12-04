import TwinJacobsthal.GSecondLogMomentFactors

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section
set_option maxHeartbeats 0
attribute [local instance 2000] Semiring.toModule Semiring.toOppositeModule
local instance : NormedCommRing (TrivSqZeroExt ℝ ℝ) := TrivSqZeroExt.instL1NormedCommRing
local instance : Module (TrivSqZeroExt ℝ ℝ) (TrivSqZeroExt ℝ ℝ) := Semiring.toModule
local instance : Module (TrivSqZeroExt ℝ ℝ)ᵐᵒᵖ (TrivSqZeroExt ℝ ℝ) := Semiring.toOppositeModule
local instance : CommRing SecondLogMomentRing := TrivSqZeroExt.commRing
local instance : NormedCommRing SecondLogMomentRing := TrivSqZeroExt.instL1NormedCommRing

def gPrimeSecondLogSum : ℝ := ∑' n : ℕ,gPrimeSecondLogTerm n

theorem gSecondLogMomentPrimeFactor_hasProd :
    HasProd gSecondLogMomentPrimeFactor (secondLogMomentValue gContourCorrection) := by
  have hp := secondLogMomentLift_eulerProduct gContourCorrection (by simp : gContourCorrection 0=0)
    gContourCorrection_one (fun h => gContourCorrection_multiplicative.map_mul_of_coprime h)
    gContourCorrection_norm_summable (gContourLogTerm_norm_summable (k:=1) (by decide))
    (gContourLogTerm_norm_summable (k:=2) (by decide))
  simp only [gSecondLogMomentLift_prime_sum (Subtype.property _)] at hp
  change HasProd (gSecondLogMomentPrimeFactor ∘ Subtype.val : {n : ℕ // n.Prime} →
    SecondLogMomentRing) _ at hp
  have h := hasProd_subtype_iff_mulIndicator.mp hp
  convert h using 1
  funext n
  by_cases hn : n.Prime
  · exact (Set.mulIndicator_of_mem (s:={m : ℕ | m.Prime}) hn gSecondLogMomentPrimeFactor).symm
  · rw [gSecondLogMomentPrimeFactor_of_not_prime hn]
    exact (Set.mulIndicator_of_not_mem (s:={m : ℕ | m.Prime}) hn gSecondLogMomentPrimeFactor).symm

theorem gSecondLogMomentPartialProduct_tendsto :
    Tendsto (fun N => gLeadingPartialProduct N*((gPrimeLogPartial N)^2-gPrimeSecondLogPartial N))
      atTop (𝓝 (kernelLogMoment gContourCorrection 2)) := by
  have h := TrivSqZeroExt.continuous_snd.tendsto (secondLogMomentValue gContourCorrection)
  have h2 := TrivSqZeroExt.continuous_snd.tendsto
    ((kernelLogMoment gContourCorrection 1,kernelLogMoment gContourCorrection 2):TrivSqZeroExt ℝ ℝ)
  simpa only [Function.comp_def,gSecondLogMomentPrimeFactor_prod,secondLogMomentPair,
    secondLogMomentValue,TrivSqZeroExt.snd_mk,neg_sq,sub_eq_add_neg] using
      h2.comp (h.comp gSecondLogMomentPrimeFactor_hasProd.tendsto_prod_nat)

theorem gPrimeSecondLogPartial_tendsto_moment :
    Tendsto gPrimeSecondLogPartial atTop
      (𝓝 (gPrimeLogSum^2-kernelLogMoment gContourCorrection 2/(18*gContourLeadingCoefficient))) := by
  have h0 : (18:ℝ)*gContourLeadingCoefficient≠0 :=
    ne_of_gt (mul_pos (by norm_num) gContourLeadingCoefficient_pos)
  have h := (gPrimeLogPartial_tendsto.pow 2).sub
    (gSecondLogMomentPartialProduct_tendsto.div gLeadingPartialProduct_tendsto h0)
  convert h using 1
  funext N
  have hN := ne_of_gt (gLeadingPartialProduct_pos N)
  dsimp
  field_simp

theorem gPrimeSecondLogTerm_hasSum_moment :
    HasSum gPrimeSecondLogTerm
      (gPrimeLogSum^2-kernelLogMoment gContourCorrection 2/(18*gContourLeadingCoefficient)) :=
  (hasSum_iff_tendsto_nat_of_nonneg gPrimeSecondLogTerm_nonneg _).mpr
    gPrimeSecondLogPartial_tendsto_moment

theorem gPrimeSecondLogTerm_summable : Summable gPrimeSecondLogTerm :=
  gPrimeSecondLogTerm_hasSum_moment.summable

theorem gPrimeSecondLogSum_nonneg : 0≤gPrimeSecondLogSum := tsum_nonneg gPrimeSecondLogTerm_nonneg

theorem gPrimeSecondLogPartial_tendsto :
    Tendsto gPrimeSecondLogPartial atTop (𝓝 gPrimeSecondLogSum) :=
  gPrimeSecondLogTerm_summable.hasSum.tendsto_sum_nat

/-- The true second logarithmic moment, including the square of the first prime sum. -/
theorem gContour_second_log_moment :
    kernelLogMoment gContourCorrection 2=
      (18*gContourLeadingCoefficient)*(gPrimeLogSum^2-gPrimeSecondLogSum) := by
  have h := gPrimeSecondLogTerm_hasSum_moment.tsum_eq
  change gPrimeSecondLogSum=_ at h
  have h0 : (18:ℝ)*gContourLeadingCoefficient≠0 :=
    ne_of_gt (mul_pos (by norm_num) gContourLeadingCoefficient_pos)
  have he : kernelLogMoment gContourCorrection 2/(18*gContourLeadingCoefficient)=
      gPrimeLogSum^2-gPrimeSecondLogSum := by linarith
  have hh := (div_eq_iff h0).mp he
  nlinarith

/-- Exact formula for the constant coefficient already defined by the G2 expansion. -/
theorem gContourConstantCoefficient_prime_sums :
    gContourConstantCoefficient=gContourLeadingCoefficient*
      (18*T6EulerConstant+12*sixWheelEulerConstant*gPrimeLogSum+
        gPrimeLogSum^2-gPrimeSecondLogSum) := by
  rw [gContourConstantCoefficient,gContour_first_log_moment,gContour_second_log_moment]
  have h : kernelLogMoment gContourCorrection 0=18*gContourLeadingCoefficient := by
    rw [gContourLeadingCoefficient]
    ring
  rw [h]
  ring

end
end TwinJacobsthal
