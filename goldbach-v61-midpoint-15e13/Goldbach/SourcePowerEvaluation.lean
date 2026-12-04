import Goldbach.HundredBTargets

/-! Composition of the preserved revision-4 ln_iv, interval multiplication,
and exp_iv models. The base must be positive; exponents may have either sign. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace SourcePower
open FixedPoint Logarithm RankinSeries

def powerInput (base exponent : Interval) : Interval :=
  mulCode (10^15) (lnInterval base) exponent

def powerInterval (base exponent : Interval) : Interval :=
  Corner.expValue (powerInput base exponent)

def PowerChecks (base exponent : Interval) : Prop :=
  0 < base.lo ∧ Corner.ExpBounds (powerInput base exponent)

instance (base exponent : Interval) : Decidable (PowerChecks base exponent) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem powerInput_sound {base exponent : Interval} {x y : ℝ}
    (hb : 0 < base.lo) (hx : Contains (10^15) base x)
    (hy : Contains (10^15) exponent y) :
    Contains (10^15) (powerInput base exponent) (Real.log x*y) :=
  mulCode_sound (by norm_num) (lnInterval_sound hb hx) hy

theorem powerInterval_sound {base exponent : Interval} {x y : ℝ}
    (hc : PowerChecks base exponent) (hx : Contains (10^15) base x)
    (hy : Contains (10^15) exponent y) :
    Contains (10^15) (powerInterval base exponent) (x^y) := by
  have hp : 0 < x := contained_pos (by norm_num : (0 : ℤ) < 10^15) hc.1 hx
  rw [Real.rpow_def_of_pos hp]
  exact Corner.expValue_sound (powerInput_sound hc.1 hx hy) hc.2

theorem powerInterval_bounds {base exponent : Interval} {x y : ℝ}
    (hc : PowerChecks base exponent) (hx : Contains (10^15) base x)
    (hy : Contains (10^15) exponent y) :
    ((powerInterval base exponent).lo : ℝ)/(10^15 : ℝ) ≤ x^y ∧
      x^y ≤ ((powerInterval base exponent).hi : ℝ)/(10^15 : ℝ) := by
  simpa only [Int.cast_pow,Int.cast_ofNat] using
    contains_bounds (by norm_num : (0 : ℤ) < 10^15) (powerInterval_sound hc hx hy)

theorem powerInterval_ordered {base exponent : Interval} {x y : ℝ}
    (hc : PowerChecks base exponent) (hx : Contains (10^15) base x)
    (hy : Contains (10^15) exponent y) :
    (powerInterval base exponent).lo ≤ (powerInterval base exponent).hi :=
  contains_ordered (powerInterval_sound hc hx hy)

theorem point_rational_power_sound (a n d : ℤ) (hd : 0 < d)
    (hc : PowerChecks (point a) (rational (10^15) n d)) :
    Contains (10^15) (powerInterval (point a) (rational (10^15) n d))
      (((a : ℝ)/(10^15 : ℝ))^((n : ℝ)/(d : ℝ))) := by
  simpa only [Int.cast_pow,Int.cast_ofNat] using
    powerInterval_sound hc (point_sound (by norm_num : (0 : ℤ) < 10^15) a)
      (rational_sound (10^15) n hd)

end SourcePower
end Goldbach
