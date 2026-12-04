import Peak102
import Amplitude98

namespace TwinBrunSieve.Certificate102
open Certificate76 Certificate90Fourier Certificate97 MeasureTheory Set
open private integrated_loss from Angular97
/-- Integrating frequency before bounding gives the quadratic loss b^2*D + 2*b*k. -/
theorem quadratic_window_lower {x y Q r b : ℝ} {m : ℕ} (hy : 0 < y) (hQ : 3 ≤ Q)
    (hn : (twinPrimeInterval x y).Nonempty) (hb : 0 ≤ b) (hbwin : b ≤ 4*(m:ℝ)+3)
    (hfit : b/angularScale y ≤ r) (hr : r ≤ 1/2) :
    ((twinPrimeInterval x y).card : ℝ)^2/(Real.pi*(y/6)) *
      (peakPrimitive m b - b^2*twinDiscrepancy x y - 2*b*cutoffFraction x y Q) ≤
        originEnergy (centers x y Q) r := by
  let Z := ((twinPrimeInterval x y).card : ℝ)
  let d := twinDiscrepancy x y
  let k := cutoffFraction x y Q
  let c := angularScale y
  have hc : 0 < c := by dsimp [c,angularScale]; positivity
  have hi := truncated_half_arc (div_nonneg hb hc.le) hfit hr (centers x y Q)
  have hloss : Continuous (fun w : ℝ => 2*(w*d+k)) := by fun_prop
  have ht := intervalIntegral.integral_mono_on (μ:=volume) hb
    (f:=fun w => Z^2*(‖uniformPeak w‖^2-2*(w*d+k)))
    (g:=fun w => realEnergy (centers x y Q) (w/c))
    ((continuous_const.mul ((uniformPeak_continuous.norm.pow 2).sub hloss)).intervalIntegrable _ _)
    (((realEnergy_continuous _).comp (continuous_id.div_const c)).intervalIntegrable _ _)
    (fun w hw => by simpa only [abs_of_nonneg hw.1] using frequency_energy (w:=w) hy hQ hn)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((uniformPeak_continuous.norm.pow 2).intervalIntegrable _ _)
      (hloss.intervalIntegrable _ _), integrated_loss,
    intervalIntegral.integral_comp_div _ hc.ne'] at ht
  have hp := peakPrimitive_lower hb hbwin
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb] at hp
  simp only [zero_div,smul_eq_mul] at ht
  have hle : Z^2*(peakPrimitive m b-b^2*d-2*b*k) ≤
      c*(∫ u in (0 : ℝ)..b/c, realEnergy (centers x y Q) u) := by
    apply le_trans _ ht
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg Z)
    linarith only [hp]
  apply le_trans _ hi
  have hle' := (div_le_iff₀ hc).mpr (by simpa only [mul_comm c] using hle)
  change Z^2/(Real.pi*(y/6))*(peakPrimitive m b-b^2*d-2*b*k) ≤ _
  calc
    _ = 2*(Z^2*(peakPrimitive m b-b^2*d-2*b*k)/c) := by dsimp [c,angularScale]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle' (by norm_num)

open Certificate98
open private integrated_amplitude from Amplitude98
theorem amplitude_window_lower {x y Q r b : ℝ} {m : ℕ} (hy : 0<y) (hQ : 3≤Q)
    (hn : (twinPrimeInterval x y).Nonempty) (hb : 0≤b) (hbwin : b≤4*(m:ℝ)+3)
    (hfit : b/angularScale y≤r) (hr : r≤1/2) :
    ((twinPrimeInterval x y).card:ℝ)^2/(Real.pi*(y/6)) *
      (peakPrimitive m b-(3*b-Real.sin b)*twinDiscrepancy x y-2*b*cutoffFraction x y Q) ≤
        originEnergy (centers x y Q) r := by
  let Z := ((twinPrimeInterval x y).card:ℝ)
  let d := twinDiscrepancy x y
  let k := cutoffFraction x y Q
  let c := angularScale y
  have hc : 0<c := by dsimp [c,angularScale]; positivity
  have hi := truncated_half_arc (div_nonneg hb hc.le) hfit hr (centers x y Q)
  have hloss : Continuous (fun w : ℝ => (3-Real.cos w)*d+2*k) := by fun_prop
  have ht := intervalIntegral.integral_mono_on (μ:=volume) hb
    (f:=fun w => Z^2*(‖uniformPeak w‖^2-((3-Real.cos w)*d+2*k)))
    (g:=fun w => realEnergy (centers x y Q) (w/c))
    ((continuous_const.mul ((uniformPeak_continuous.norm.pow 2).sub hloss)).intervalIntegrable _ _)
    (((realEnergy_continuous _).comp (continuous_id.div_const c)).intervalIntegrable _ _)
    (fun w _ => by convert amplitude_energy (w:=w) hy hQ hn using 1 <;> dsimp [Z,d,k,c] <;> ring)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((uniformPeak_continuous.norm.pow 2).intervalIntegrable _ _)
      (hloss.intervalIntegrable _ _),integrated_amplitude,
    intervalIntegral.integral_comp_div _ hc.ne'] at ht
  have hp := peakPrimitive_lower hb hbwin
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb] at hp
  simp only [zero_div,smul_eq_mul] at ht
  have hle : Z^2*(peakPrimitive m b-(3*b-Real.sin b)*d-2*b*k) ≤
      c*(∫ u in (0:ℝ)..b/c,realEnergy (centers x y Q) u) := by
    apply le_trans _ ht
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg Z)
    linarith only [hp]
  apply le_trans _ hi
  have hle' := (div_le_iff₀ hc).mpr (by simpa only [mul_comm c] using hle)
  change Z^2/(Real.pi*(y/6))*(peakPrimitive m b-(3*b-Real.sin b)*d-2*b*k) ≤ _
  calc
    _ = 2*(Z^2*(peakPrimitive m b-(3*b-Real.sin b)*d-2*b*k)/c) := by dsimp [c,angularScale]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle' (by norm_num)

theorem mixed_window_lower {x y Q r b : ℝ} {m : ℕ} (hy : 0<y) (hQ : 3≤Q)
    (hn : (twinPrimeInterval x y).Nonempty) (hb : 0≤b) (hbwin : b≤4*(m:ℝ)+3)
    (hfit : b/angularScale y≤r) (hr : r≤1/2) :
    ((twinPrimeInterval x y).card:ℝ)^2/(Real.pi*(y/6)) *
      (peakPrimitive m b-min (b^2) (3*b+1)*twinDiscrepancy x y-2*b*cutoffFraction x y Q) ≤
        originEnergy (centers x y Q) r := by
  by_cases h : b^2≤3*b+1
  · rw [min_eq_left h]
    exact quadratic_window_lower hy hQ hn hb hbwin hfit hr
  · rw [min_eq_right (le_of_not_ge h)]
    apply le_trans _ (amplitude_window_lower hy hQ hn hb hbwin hfit hr)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hd : 0≤twinDiscrepancy x y := integral_nonneg fun _ => abs_nonneg _
    have hs := mul_le_mul_of_nonneg_right (Real.neg_one_le_sin b) hd
    nlinarith only [hs]
end TwinBrunSieve.Certificate102
