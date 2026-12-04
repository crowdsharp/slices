import Pass80Factors
import Pass80Core
import Pass79Evaluator
import Pass78Count
import Pass70Strict
import Pass83Cover
import Pass70Euler
import Pass70Identification
import Mathlib.Data.Complex.ExponentialBounds
import TwinBrunSieve.TwinPrimeIntervals
import Pass83Tally
import Pass83TallySound
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Pass76Counts
import Pass73Constant
import BrunTitchmarsh.EulerGamma47

namespace TwinBrunSieve.Certificate86
open Certificate70 Certificate73 Certificate74 Certificate76 Certificate83

theorem sharp_shift_lower {m l b d : ℝ} (hm : 1<m) (hl : 0<l) (hlm : l ≤ Real.log m)
    (hb : 0<b) (hd : 0<d) (h5 : b^5 ≤ m) (h2 : d^2 ≤ m) :
    975373/100000-(530377/100000+(4920007/100)/b+(9161/100)/d)/l ≤ printedShift m := by
  have hm0 : 0<m := by linarith
  have hroot : b ≤ m^(1/5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Real.rpow_nonneg hm0.le _)
    rw [← Real.rpow_mul_natCast hm0.le]; norm_num; exact h5
  have hsqrt : d ≤ m^(1/2:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (Real.rpow_nonneg hm0.le _)
    rw [← Real.rpow_mul_natCast hm0.le]; norm_num; exact h2
  unfold printedShift
  apply sub_le_sub_left
  apply div_le_div₀ (by positivity) _ hl hlm
  rw [Real.rpow_neg hm0.le,Real.rpow_neg hm0.le,←div_eq_mul_inv,←div_eq_mul_inv]
  exact add_le_add (add_le_add_left (div_le_div_of_nonneg_left (by norm_num) hb hroot) _)
    (div_le_div_of_nonneg_left (by norm_num) hd hsqrt)

end TwinBrunSieve.Certificate86
