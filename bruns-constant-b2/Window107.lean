import Frequency107

namespace TwinBrunSieve.Certificate107
open Certificate76 Certificate90Fourier Certificate97 MeasureTheory Set
set_option maxHeartbeats 1000000
private theorem integrated_quartic (b d k : ℝ) :
    (∫ w in (0:ℝ)..b, ((8/3-(14/9)*Real.cos w-(2/9)*Real.cos (2*w))*d+2*k)) =
      ((8/3)*b-(14/9)*Real.sin b-(1/9)*Real.sin (2*b))*d+2*b*k := by
  have hcos2 : (∫ w in (0:ℝ)..b, Real.cos (2*w)) = Real.sin (2*b)/2 := by
    rw [intervalIntegral.integral_comp_mul_left]
    · simp [integral_cos, smul_eq_mul]
      ring
    · norm_num
  have hc2 : Continuous (fun w : ℝ => Real.cos (2*w)) := by fun_prop
  have heq : (fun w : ℝ => (8/3-(14/9)*Real.cos w-(2/9)*Real.cos (2*w))*d+2*k) =
      (fun w : ℝ => ((8/3)*d+2*k-((14/9)*d)*Real.cos w)-((2/9)*d)*Real.cos (2*w)) := by
    funext w
    ring
  rw [heq,intervalIntegral.integral_sub
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _)
    ((continuous_const.mul hc2).intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_cos,hcos2,intervalIntegral.integral_const]
  simp only [sub_zero,Real.sin_zero,smul_eq_mul]
  ring

theorem quartic_window_lower {x y Q r b : ℝ} {m : ℕ} (hy : 0<y) (hQ : 3≤Q)
    (hn : (twinPrimeInterval x y).Nonempty) (hb : 0≤b) (hbwin : b≤4*(m:ℝ)+3)
    (hfit : b/angularScale y≤r) (hr : r≤1/2) :
    ((twinPrimeInterval x y).card:ℝ)^2/(Real.pi*(y/6)) *
      (Certificate102.peakPrimitive m b-((8/3)*b-(14/9)*Real.sin b-(1/9)*Real.sin (2*b))*twinDiscrepancy x y-2*b*cutoffFraction x y Q) ≤
        originEnergy (centers x y Q) r := by
  let Z := ((twinPrimeInterval x y).card:ℝ)
  let d := twinDiscrepancy x y
  let k := cutoffFraction x y Q
  let c := angularScale y
  have hc : 0<c := by dsimp [c,angularScale]; positivity
  have hi := truncated_half_arc (div_nonneg hb hc.le) hfit hr (centers x y Q)
  have hloss : Continuous (fun w : ℝ => (8/3-(14/9)*Real.cos w-(2/9)*Real.cos (2*w))*d+2*k) := by fun_prop
  have ht := intervalIntegral.integral_mono_on (μ:=volume) hb
    (f:=fun w => Z^2*(‖uniformPeak w‖^2-((8/3-(14/9)*Real.cos w-(2/9)*Real.cos (2*w))*d+2*k)))
    (g:=fun w => realEnergy (centers x y Q) (w/c))
    ((continuous_const.mul ((uniformPeak_continuous.norm.pow 2).sub hloss)).intervalIntegrable _ _)
    (((realEnergy_continuous _).comp (continuous_id.div_const c)).intervalIntegrable _ _)
    (fun w _ => by convert quartic_amplitude_energy (w:=w) hy hQ hn using 1 <;> dsimp [Z,d,k,c] <;> ring)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((uniformPeak_continuous.norm.pow 2).intervalIntegrable _ _)
      (hloss.intervalIntegrable _ _),integrated_quartic,
    intervalIntegral.integral_comp_div _ hc.ne'] at ht
  have hp := Certificate102.peakPrimitive_lower hb hbwin
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb] at hp
  simp only [zero_div,smul_eq_mul] at ht
  have hle : Z^2*(Certificate102.peakPrimitive m b-((8/3)*b-(14/9)*Real.sin b-(1/9)*Real.sin (2*b))*d-2*b*k) ≤
      c*(∫ u in (0:ℝ)..b/c,realEnergy (centers x y Q) u) := by
    apply le_trans _ ht
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg Z)
    linarith only [hp]
  apply le_trans _ hi
  have hle' := (div_le_iff₀ hc).mpr (by simpa only [mul_comm c] using hle)
  change Z^2/(Real.pi*(y/6))*(Certificate102.peakPrimitive m b-((8/3)*b-(14/9)*Real.sin b-(1/9)*Real.sin (2*b))*d-2*b*k) ≤ _
  calc
    _ = 2*(Z^2*(Certificate102.peakPrimitive m b-((8/3)*b-(14/9)*Real.sin b-(1/9)*Real.sin (2*b))*d-2*b*k)/c) := by dsimp [c,angularScale]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle' (by norm_num)

/-- A rational-only loss suitable for exact finite-bin certificates. -/
theorem quartic_mixed_window_lower {x y Q r b : ℝ} {m : ℕ} (hy : 0<y) (hQ : 3≤Q)
    (hn : (twinPrimeInterval x y).Nonempty) (hb : 0≤b) (hbwin : b≤4*(m:ℝ)+3)
    (hfit : b/angularScale y≤r) (hr : r≤1/2) :
    ((twinPrimeInterval x y).card:ℝ)^2/(Real.pi*(y/6)) *
      (Certificate102.peakPrimitive m b-min (b^2) ((8/3)*b+5/3)*twinDiscrepancy x y-2*b*cutoffFraction x y Q) ≤
        originEnergy (centers x y Q) r := by
  by_cases h : b^2≤(8/3)*b+5/3
  · rw [min_eq_left h]
    exact Certificate102.quadratic_window_lower hy hQ hn hb hbwin hfit hr
  · rw [min_eq_right (le_of_not_ge h)]
    apply le_trans _ (quartic_window_lower hy hQ hn hb hbwin hfit hr)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hd : 0≤twinDiscrepancy x y := integral_nonneg fun _ => abs_nonneg _
    have hs := mul_le_mul_of_nonneg_right (Real.neg_one_le_sin b) hd
    have hs2 := mul_le_mul_of_nonneg_right (Real.neg_one_le_sin (2*b)) hd
    nlinarith only [hs,hs2]

end TwinBrunSieve.Certificate107
