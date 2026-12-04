import Angular97

namespace TwinBrunSieve.Certificate98
open Certificate76 Certificate90Fourier Certificate97 MeasureTheory Set
set_option maxHeartbeats 1000000

private theorem square_loss_refined {s p e : ℝ} (hs : 0≤s) (hp : 0≤p)
    (he : 0≤e) (h : s-e≤p) : s^2-2*s*e ≤ p^2 := by
  by_cases hle : s≤p
  · nlinarith only [pow_le_pow_left₀ hs hle 2,mul_nonneg hs he]
  · have hd : 0≤s-p := by linarith only [hle]
    have hh := mul_le_mul_of_nonneg_left (show s-p≤e by linarith only [h]) (show 0≤2*s by positivity)
    nlinarith only [hh,sq_nonneg (s-p)]

theorem peak_frequency_upper (w : ℝ) :
    2*‖uniformPeak w‖*|w| ≤ 3-Real.cos w := by
  by_cases hz : w=0
  · simp [hz]
  · have he : (‖uniformPeak w‖*|w|)^2=2*(1-Real.cos w) := by
      rw [mul_pow,sq_abs,uniformPeak_sq hz,div_mul_cancel₀ _ (pow_ne_zero 2 hz)]
    nlinarith only [sq_nonneg (‖uniformPeak w‖*|w|-2),he]

theorem amplitude_energy {x y Q w : ℝ} (hy : 0<y) (hQ : 3≤Q)
    (hn : (twinPrimeInterval x y).Nonempty) :
    ((twinPrimeInterval x y).card:ℝ)^2 *
      (‖uniformPeak w‖^2-(3-Real.cos w)*twinDiscrepancy x y-2*cutoffFraction x y Q) ≤
        realEnergy (centers x y Q) (w/angularScale y) := by
  let Z := ((twinPrimeInterval x y).card:ℝ)
  let P := ‖sieveFourierPolynomial (centers x y Q) (fun _ => 1)
    ((w/angularScale y:ℝ):AddCircle (1:ℝ))‖
  have hZ : 0<Z := by dsimp [Z]; exact_mod_cast Finset.card_pos.mpr hn
  have hu := sifted_peak_lower hy hQ hn (w/angularScale y)
  have he : 2*Real.pi*(w/angularScale y)*y/6=w := by
    unfold angularScale; field_simp [Real.pi_ne_zero,hy.ne']; ring
  dsimp only at hu
  rw [he] at hu
  have hd : 0≤twinDiscrepancy x y := integral_nonneg fun _ => abs_nonneg _
  have hk : 0≤cutoffFraction x y Q := div_nonneg (Nat.cast_nonneg _) hZ.le
  have hb : ‖uniformPeak w‖-(|w| * twinDiscrepancy x y+cutoffFraction x y Q) ≤ P/Z := by
    apply (le_div_iff₀ hZ).mpr
    change Z*(‖uniformPeak w‖-|w| * twinDiscrepancy x y)-_ ≤ P at hu
    unfold cutoffFraction
    change (‖uniformPeak w‖-(|w| * twinDiscrepancy x y+_/Z))*Z ≤ P
    rw [sub_mul,add_mul,div_mul_cancel₀ _ hZ.ne']
    linarith only [hu]
  have hs := square_loss_refined (norm_nonneg _) (div_nonneg (norm_nonneg _) hZ.le)
    (add_nonneg (mul_nonneg (abs_nonneg w) hd) hk) hb
  have hf := mul_le_mul_of_nonneg_right (peak_frequency_upper w) hd
  have hc := mul_le_mul_of_nonneg_right (uniformPeak_norm_le_one w) hk
  have hsq : ‖uniformPeak w‖^2-(3-Real.cos w)*twinDiscrepancy x y-2*cutoffFraction x y Q ≤ (P/Z)^2 := by
    nlinarith only [hs,hf,hc]
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos hZ)] at hsq
  exact (mul_comm _ _).le.trans hsq

private theorem integrated_amplitude (b d k : ℝ) :
    (∫ w in (0:ℝ)..b, ((3-Real.cos w)*d+2*k)) = (3*b-Real.sin b)*d+2*b*k := by
  have hi : IntervalIntegrable (fun w : ℝ => (3-Real.cos w)*d) volume 0 b :=
    ((continuous_const.sub Real.continuous_cos).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_sub intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable _ _),integral_cos,
    intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp only [sub_zero,Real.sin_zero,smul_eq_mul]
  ring

theorem amplitude_window_lower {x y Q r b : ℝ} (hy : 0<y) (hQ : 3≤Q)
    (hn : (twinPrimeInterval x y).Nonempty) (hb : 0≤b) (hb16 : b≤16)
    (hfit : b/angularScale y≤r) (hr : r≤1/2) :
    ((twinPrimeInterval x y).card:ℝ)^2/(Real.pi*(y/6)) *
      (peakPrimitive b-(3*b-Real.sin b)*twinDiscrepancy x y-2*b*cutoffFraction x y Q) ≤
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
  have hp := peakPrimitive_lower hb hb16
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb] at hp
  simp only [zero_div,smul_eq_mul] at ht
  have hle : Z^2*(peakPrimitive b-(3*b-Real.sin b)*d-2*b*k) ≤
      c*(∫ u in (0:ℝ)..b/c,realEnergy (centers x y Q) u) := by
    apply le_trans _ ht
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg Z)
    linarith only [hp]
  apply le_trans _ hi
  have hle' := (div_le_iff₀ hc).mpr (by simpa only [mul_comm c] using hle)
  change Z^2/(Real.pi*(y/6))*(peakPrimitive b-(3*b-Real.sin b)*d-2*b*k) ≤ _
  calc
    _ = 2*(Z^2*(peakPrimitive b-(3*b-Real.sin b)*d-2*b*k)/c) := by dsimp [c,angularScale]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle' (by norm_num)

theorem mixed_window_lower {x y Q r b : ℝ} (hy : 0<y) (hQ : 3≤Q)
    (hn : (twinPrimeInterval x y).Nonempty) (hb : 0≤b) (hb16 : b≤16)
    (hfit : b/angularScale y≤r) (hr : r≤1/2) :
    ((twinPrimeInterval x y).card:ℝ)^2/(Real.pi*(y/6)) *
      (peakPrimitive b-min (b^2) (3*b+1)*twinDiscrepancy x y-2*b*cutoffFraction x y Q) ≤
        originEnergy (centers x y Q) r := by
  by_cases h : b^2≤3*b+1
  · rw [min_eq_left h]
    exact quadratic_window_lower hy hQ hn hb hb16 hfit hr
  · rw [min_eq_right (le_of_not_ge h)]
    apply le_trans _ (amplitude_window_lower hy hQ hn hb hb16 hfit hr)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hd : 0≤twinDiscrepancy x y := integral_nonneg fun _ => abs_nonneg _
    have hs := mul_le_mul_of_nonneg_right (Real.neg_one_le_sin b) hd
    nlinarith only [hs]
end TwinBrunSieve.Certificate98
