import JacobsthalFormal.PrimeTailAbelV229
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The weighted prime correction tail as an absolutely convergent integral.
The series is the existing correction series, with its exact floor cutoff.
No Brun--Titchmarsh assumption is needed for convergence or this identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal
open MeasureTheory intervalIntegral Filter Set
open scoped Topology BigOperators
noncomputable section

/-- The correction series beyond the real endpoint `a`. -/
def weightedPrimeCorrectionTail (a : ℝ) : ℝ :=
  (∑' p : ℕ, mertensWeightedCorrection p) - primePowerCorrection ⌊a⌋₊

/-- The centered prime-count integrand in the Abel identity. -/
def weightedPrimeTailIntegrand (a t : ℝ) : ℝ :=
  (primeCountingReal t-primeCountingReal a)*weightedPrimeTailKernel t

theorem weightedPrimeCorrectionTail_eq_tsum (a : ℝ) :
    weightedPrimeCorrectionTail a =
      ∑' k : ℕ, mertensWeightedCorrection (k+(⌊a⌋₊+1)) := by
  have h := sum_add_tsum_nat_add (⌊a⌋₊+1) mertensWeightedCorrection_summable
  rw [mertensWeightedCorrection_prefix] at h
  dsimp [weightedPrimeCorrectionTail]
  linarith

theorem weightedPrimeCorrectionTail_nonneg (a : ℝ) :
    0 ≤ weightedPrimeCorrectionTail a := by
  rw [weightedPrimeCorrectionTail_eq_tsum]
  exact tsum_nonneg (fun k => mertensWeightedCorrection_nonneg _)

theorem mertensWeightedCorrection_Ioc_eq_sub {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, mertensWeightedCorrection p) =
      primePowerCorrection ⌊b⌋₊-primePowerCorrection ⌊a⌋₊ := by
  have he : Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ = Finset.Ico (⌊a⌋₊+1) (⌊b⌋₊+1) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [he, Finset.sum_Ico_eq_sub _ (Nat.add_le_add_right (Nat.floor_le_floor hab) 1),
    mertensWeightedCorrection_prefix, mertensWeightedCorrection_prefix]

theorem primePowerCorrection_floor_tendsto :
    Tendsto (fun b : ℝ => primePowerCorrection ⌊b⌋₊) atTop
      (𝓝 (∑' p : ℕ, mertensWeightedCorrection p)) := by
  have hn : Tendsto (fun b : ℝ => ⌊b⌋₊+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  simpa only [Function.comp_def, mertensWeightedCorrection_prefix] using
    mertensWeightedCorrection_summable.hasSum.tendsto_sum_nat.comp hn

theorem mertensWeightedCorrection_Ioc_tendsto (a : ℝ) :
    Tendsto (fun b : ℝ => ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, mertensWeightedCorrection p)
      atTop (𝓝 (weightedPrimeCorrectionTail a)) := by
  apply (primePowerCorrection_floor_tendsto.sub_const (primePowerCorrection ⌊a⌋₊)).congr'
  filter_upwards [eventually_ge_atTop a] with b hb
  exact (mertensWeightedCorrection_Ioc_eq_sub hb).symm

/-- Integrability on every finite interval; no infinite-integral convention is used. -/
theorem weightedPrimeTailIntegrand_integrableOn_Icc {a : ℝ} (ha : 1 < a) (b : ℝ) :
    IntegrableOn (weightedPrimeTailIntegrand a) (Icc a b) := by
  have hc : IntegrableOn primeCountingReal (Icc a b) := by
    rw [show primeCountingReal = supportCumulative primeCountWeight from
      funext primeCountingReal_eq_supportCumulative]
    exact supportCumulative_integrable primeCountWeight a b
  have hs : IntegrableOn (fun t => primeCountingReal t-primeCountingReal a) (Icc a b) :=
    hc.sub continuousOn_const.integrableOn_Icc
  exact hs.mul_continuousOn
    (weightedPrimeTailKernel_continuousOn ha) isCompact_Icc

/-- The finite Abel integrals converge to the actual correction-series tail. -/
theorem weightedPrimeTail_integral_tendsto {a : ℝ} (ha : 1 < a) :
    Tendsto (fun b : ℝ => ∫ t in a..b, weightedPrimeTailIntegrand a t) atTop
      (𝓝 (weightedPrimeCorrectionTail a)) := by
  have h := (mertensWeightedCorrection_Ioc_tendsto a).sub
    (weightedPrimeTail_boundary_tendsto_zero a)
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [mertensWeightedCorrection_finite_abel ha hb]
  dsimp [weightedPrimeTailIntegrand]
  ring

end
end JacobsthalFormal
