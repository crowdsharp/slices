import Sine108
import Window107

namespace TwinBrunSieve.Certificate108
open Certificate76 Certificate90Fourier Certificate97 MeasureTheory Set
set_option maxHeartbeats 1000000
/-- Retain signed endpoint terms using exact rational Taylor polynomials. -/
theorem signed_window_lower {x y Q r b : ℝ} {m : ℕ} (hy : 0<y) (hQ : 3≤Q)
    (hn : (twinPrimeInterval x y).Nonempty) (hb : 0≤b) (hcap : b≤30)
    (hbwin : b≤4*(m:ℝ)+3) (hfit : b/angularScale y≤r) (hr : r≤1/2) :
    ((twinPrimeInterval x y).card:ℝ)^2/(Real.pi*(y/6)) *
      (Certificate102.peakPrimitive m b-signedLoss b*twinDiscrepancy x y-2*b*cutoffFraction x y Q) ≤
        originEnergy (centers x y Q) r := by
  unfold signedLoss
  by_cases h : min (b^2) ((8/3)*b+5/3) ≤
      max 0 ((8/3)*b-(14/9)*sineLower 16 b-(1/9)*sineLower 16 (2*b))
  · rw [min_eq_left h]
    exact Certificate107.quartic_mixed_window_lower hy hQ hn hb hbwin hfit hr
  · rw [min_eq_right (le_of_not_ge h)]
    apply le_trans _ (Certificate107.quartic_window_lower hy hQ hn hb hbwin hfit hr)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hd : 0≤twinDiscrepancy x y := integral_nonneg fun _ => abs_nonneg _
    have hs := sine_lower_variable_order (m:=16) hb (by norm_num; linarith : b≤4*(16:ℝ)+1)
    have hs2 := sine_lower_variable_order (m:=16) (by positivity : 0≤2*b)
      (by norm_num; linarith : 2*b≤4*(16:ℝ)+1)
    have hbound : (8/3)*b-(14/9)*Real.sin b-(1/9)*Real.sin (2*b) ≤
        max 0 ((8/3)*b-(14/9)*sineLower 16 b-(1/9)*sineLower 16 (2*b)) := by
      apply le_trans _ (le_max_right _ _)
      linarith only [hs,hs2]
    have hm := mul_le_mul_of_nonneg_right hbound hd
    linarith only [hm]
end TwinBrunSieve.Certificate108
