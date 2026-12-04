import Window102

namespace TwinBrunSieve.Certificate107
open Certificate76 Certificate90Fourier Certificate97 MeasureTheory Set
set_option maxHeartbeats 1000000
/-- A quartic majorant on the full amplitude range, with an exact nonnegative remainder. -/
theorem quartic_majorant {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    4*t ≤ 8/9+(44/9)*t^2-(16/9)*t^4 := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1)
    (show 0≤t+2 by linarith)) (sq_nonneg (t-1/2))
  nlinarith only [h]

/-- Two harmonics give a smaller integrated loss than the one-harmonic majorant. -/
theorem quartic_frequency_upper (w : ℝ) :
    2*‖uniformPeak w‖*|w| ≤ 8/3-(14/9)*Real.cos w-(2/9)*Real.cos (2*w) := by
  by_cases hz : w=0
  · norm_num [hz]
  · let t := ‖uniformPeak w‖*|w|/2
    have ht : 0≤t := by dsimp [t]; positivity
    have he : t^2=(1-Real.cos w)/2 := by
      dsimp [t]
      rw [div_pow,mul_pow,sq_abs,uniformPeak_sq hz,div_mul_cancel₀ _ (pow_ne_zero 2 hz)]
      ring
    have ht1 : t≤1 := by nlinarith only [he,Real.neg_one_le_cos w,sq_nonneg (t-1)]
    have h := quartic_majorant ht ht1
    have he4 : t^4=((1-Real.cos w)/2)^2 := by rw [show t^4=(t^2)^2 by ring,he]
    rw [he4,he] at h
    rw [Real.cos_two_mul]
    dsimp only [t] at h
    nlinarith only [h]

open private square_loss_refined from Amplitude98
theorem quartic_amplitude_energy {x y Q w : ℝ} (hy : 0<y) (hQ : 3≤Q)
    (hn : (twinPrimeInterval x y).Nonempty) :
    ((twinPrimeInterval x y).card:ℝ)^2 *
      (‖uniformPeak w‖^2-(8/3-(14/9)*Real.cos w-(2/9)*Real.cos (2*w))*twinDiscrepancy x y-2*cutoffFraction x y Q) ≤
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
  have hf := mul_le_mul_of_nonneg_right (quartic_frequency_upper w) hd
  have hc := mul_le_mul_of_nonneg_right (uniformPeak_norm_le_one w) hk
  have hsq : ‖uniformPeak w‖^2-(8/3-(14/9)*Real.cos w-(2/9)*Real.cos (2*w))*twinDiscrepancy x y-2*cutoffFraction x y Q ≤ (P/Z)^2 := by
    nlinarith only [hs,hf,hc]
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos hZ)] at hsq
  exact (mul_comm _ _).le.trans hsq
end TwinBrunSieve.Certificate107
