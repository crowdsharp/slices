import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace TwinBrunSieve.Certificate91
open MeasureTheory Set Real

noncomputable def savedDensity (t : ℝ) := (16/(Real.log t)^3)/t
theorem saved_integral {a b : ℝ} (ha : 1<a) (hab : a≤b) :
    (∫ t in a..b, savedDensity t) = 8/(Real.log a)^2 - 8/(Real.log b)^2 := by
  have hd (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt (fun z : ℝ => -(8/(Real.log z)^2)) (savedDensity t) t := by
    have ht1 := ha.trans_le ((uIcc_of_le hab) ▸ ht).1
    have h0 := zero_lt_one.trans ht1
    have hL := Real.log_pos ht1
    convert ((hasDerivAt_const t (8:ℝ)).div ((Real.hasDerivAt_log h0.ne').pow 2) (pow_ne_zero _ hL.ne')).neg using 1
    dsimp [savedDensity]; field_simp; ring
  have hcont : ContinuousOn savedDensity (Icc a b) := by
    unfold savedDensity
    have h0 (t : ℝ) (h : t ∈ Icc a b) := zero_lt_one.trans (ha.trans_le h.1)
    exact (continuousOn_const.div ((Real.continuousOn_log.mono fun t h => (h0 t h).ne').pow 3)
      (fun t h => pow_ne_zero _ (Real.log_pos (ha.trans_le h.1)).ne')).div continuousOn_id (fun t h => (h0 t h).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hab)
  linarith only [h]
end TwinBrunSieve.Certificate91
