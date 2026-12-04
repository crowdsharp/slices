import Pass103.Subtraction
import Subcubic.Wheel210OneLargePrime

namespace Subcubic.Pass103
open Wheel210 Oppermann

theorem denominator {X W a s B L ε c : ℝ} (hm : PartialMertensInput 100000 ε)
    (he : 0≤ε) (hx : 1<X) (ha : 0<a) (has : a≤s) (hs : s<2*a)
    (hz : 100000≤X^a) (hw : 1000000≤W) (hc : 1/2≤c) (hc1 : c≤1) (hwc : W=c*X^s)
    (hB : Real.log (s/a) ≤ B) (hL0 : 0<L) (hL : L≤Real.log X) :
    Real.log W+2628/1000 - (100000/99999)*((s*B-(s-a)+ε*(s-a))*Real.log X+
      (273/100-(1-c))*(B+ε)+(227/100)*(min B (12/(a*L))+ε)) ≤ (35/8)*selbergDenominator W (X^a) := by
  have hx0 : 0<X := by linarith
  have hl := Real.log_pos hx
  have hle : W≤X^s := hwc.trans_le (mul_le_of_le_one_left (Real.rpow_pos_of_pos hx0 s).le hc1)
  have hzZ := Real.rpow_le_rpow_of_exponent_le hx.le has
  have hwz : W<(X^a)^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx0.le]
    norm_num only [Nat.cast_ofNat]
    apply hle.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hx _)
    linarith
  have hratio : Real.log (Real.log (X^s))-Real.log (Real.log (X^a))≤B := by
    rw [Real.log_rpow hx0,Real.log_rpow hx0,← Real.log_div (mul_pos (ha.trans_le has) hl).ne' (mul_pos ha hl).ne',mul_div_mul_right _ _ hl.ne']
    exact hB
  have hsub := subtraction_at_envelope hm he hz hc hc1 hwc (show 0≤W by linarith) hzZ hratio
  have hbudget : mertensUnitLogBudget (X^s) (X^a) (273/100-(1-c)) ε ≤
      (s*B-(s-a)+ε*(s-a))*Real.log X+(273/100-(1-c))*(B+ε) := by
    have hp : 0≤Real.log (X^s)+(273/100-(1-c)) := by rw [Real.log_rpow hx0]; linarith only [mul_nonneg (ha.le.trans has) hl.le,hc]
    have hh := mul_le_mul_of_nonneg_left hratio hp
    unfold mertensUnitLogBudget unitLogWeight
    simp only [Real.log_rpow hx0] at hh ⊢
    linarith only [hh]
  have ht := min_le_min_left B (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤12)
    (mul_pos ha hL0) (mul_le_mul_of_nonneg_left hL ha.le))
  rw [← Real.log_rpow hx0] at ht
  rw [selbergDenominator_one_large_prime (by linarith only [hw]) (by linarith only [hz]) hwz]
  linarith only [fullSelbergDenominator_lower_2628_from_1000000 hw,hsub,hbudget,ht]

end Subcubic.Pass103
