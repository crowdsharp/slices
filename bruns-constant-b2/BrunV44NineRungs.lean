import BrunV44TailTransfer
import Brun110

open Set MeasureTheory Real Filter Topology
namespace TwinBrunSieve.MasterCoordinator
open Certificate77 Certificate91 Certificate114Brun
open private saved_integrable from BrunCombined94

set_option maxHeartbeats 1600000

private noncomputable def logModel (t : ℝ) := densityV44 twinConstant (Real.log t) / t
private noncomputable abbrev baseline := (214/5 : ℝ)
private theorem atStart : baseline ≤ Real.log x0 := by unfold baseline; linarith only [log_x0_lower]

private theorem log_integrable {a b : ℝ} (ha : 0<a) (hab : a≤b) (hl : baseline≤Real.log a) :
    IntervalIntegrable logModel volume a b := by
  have hm (t : ℝ) (ht : t ∈ Icc a b) : baseline ≤ Real.log t :=
    hl.trans (Real.log_le_log ha ht.1)
  exact (((densityV44_continuousOn _).comp
    (Real.continuousOn_log.mono fun t ht => (ha.trans_le ht.1).ne') hm).div
    continuousOn_id (fun t ht => (ha.trans_le ht.1).ne')).intervalIntegrable_of_Icc hab

private def Gap (U s k : ℝ) := ∀ u : ℝ, U ≤ u →
  16*twinConstant/(u*(u+s)) + k/u^3 ≤ densityV44 twinConstant u

private theorem extend_gap {U V s r k d : ℝ} (hU : U≤V) (old : Gap U s k)
    (step : ∀ u : ℝ, V≤u → 16*twinConstant/(u*(u+r)) + d/u^3 ≤
      16*twinConstant/(u*(u+s))) : Gap V r (k+d) := by
  intro u hu
  rw [add_div]
  linarith only [step u hu, old u (hU.trans hu)]

private def Rung (U k : ℝ) := ∀ t : ℝ, Real.exp U ≤ t →
    countDensity t + (k/(83/5))*Certificate93Brun.savedDensity t ≤ logModel t

private theorem scale_count (t d : ℝ) (ht : 0 < t) :
    2/t^2*(8*twinConstant*t/d) = (16*twinConstant/d)/t := by
  by_cases hd : d = 0
  · simp [hd]
  · field_simp [ht.ne', hd]
    ring

private theorem rung_of_gap {U s k : ℝ} (gap : Gap U s k)
    (count : ∀ {t : ℝ}, 0<t → U≤Real.log t →
      (twinPrimeCount t:ℝ) < 8*twinConstant*t/(Real.log t*(Real.log t+s))) :
    Rung U k := by
  intro t ht
  have hp := (Real.exp_pos U).trans_le ht
  have hl : U ≤ Real.log t := by simpa using Real.log_le_log (Real.exp_pos U) ht
  have hc := mul_le_mul_of_nonneg_left (count hp hl).le (show 0≤2/t^2 by positivity)
  have hg := div_le_div_of_nonneg_right (gap _ hl) hp.le
  unfold countDensity logModel Certificate93Brun.savedDensity
  apply (add_le_add_right hc _).trans
  apply le_trans _ hg
  apply le_of_eq
  rw [scale_count _ _ hp, add_div]
  ring

private noncomputable def surplus (b : ℝ) : ℝ :=
  ∫ t in x0..b, (logModel t - countDensity t)

private theorem surplus_step {U k b : ℝ} (hU : 270 ≤ U) (hb : Real.exp U ≤ b) (r : Rung U k) :
    surplus (Real.exp U) + (k/2)/U^2 - (k/2)/(Real.log b)^2 ≤ surplus b := by
  let a := Real.exp U
  have ha : 1<a := Real.one_lt_exp_iff.mpr (by linarith)
  have h0 := zero_lt_one.trans ha
  have hx0 : 0<x0 := by norm_num [x0]
  have hla : Real.log a = U := Real.log_exp _
  have hxa : x0≤a := by
    have h := Certificate90Fourier.finite_length_large h0 (show 250 ≤ Real.log a by rw [hla]; linarith)
    linarith only [h,show x0≤10^40 by norm_num [x0]]
  have hmi := log_integrable h0 hb (show baseline≤Real.log a by rw [hla]; change 214/5≤U; linarith)
  have hci := count_integrable h0 hb
  have hs := saved_integrable ha hb
  have hmono := intervalIntegral.integral_mono_on hb (hs.const_mul (k/(83/5))) (hmi.sub hci)
    (fun t ht => (le_sub_iff_add_le').mpr (r t ht.1))
  rw [intervalIntegral.integral_const_mul,Certificate93Brun.saved_integral ha hb,hla] at hmono
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((log_integrable hx0 hxa atStart).sub (count_integrable hx0 hxa)) (hmi.sub hci)
  change surplus a + _ - _ ≤ _
  unfold surplus
  rw [← hadd]
  change _ ≤ ∫ t in a..b, (logModel t - countDensity t) at hmono
  rw [show k/(83/5)*((83/10)/U^2-(83/10)/(Real.log b)^2) =
      (k/2)/U^2-(k/2)/(Real.log b)^2 by ring] at hmono
  linarith only [hmono]

private theorem finite_model_upper {b : ℝ} (hb : x0 ≤ b) :
    (∫ t in x0..b, logModel t) ≤ (444819799508:ℝ)/10^12 := by
  have hx0 : 0 < x0 := by norm_num [x0]
  have hsub : (∫ t in x0..b, logModel t) = ∫ u in Real.log x0..Real.log b, densityV44 twinConstant u := by
    apply intervalIntegral.integral_comp_mul_deriv' (f:=Real.log) (f':=fun t => t⁻¹)
      (g:=densityV44 twinConstant) (fun t ht => Real.hasDerivAt_log (hx0.trans_le ((uIcc_of_le hb) ▸ ht).1).ne')
      (continuousOn_id.inv₀ (fun t ht => (hx0.trans_le ((uIcc_of_le hb) ▸ ht).1).ne'))
    apply (densityV44_continuousOn _).mono
    rintro _ ⟨t,ht,rfl⟩
    have h := atStart.trans (Real.log_le_log hx0 ((uIcc_of_le hb) ▸ ht).1)
    change 214/5 ≤ _ at h
    exact h
  rw [hsub,intervalIntegral.integral_of_le (Real.log_le_log hx0 hb)]
  apply le_trans _ v44_log_integral_sharpened
  apply setIntegral_mono_set (densityV44_integrable_tail twinConstant_pos.le atStart) _
    (Filter.Eventually.of_forall (fun _ h => h.1))
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
  exact (densityV44_bounds twinConstant_pos.le (atStart.trans (le_of_lt hu))).1

end TwinBrunSieve.MasterCoordinator
