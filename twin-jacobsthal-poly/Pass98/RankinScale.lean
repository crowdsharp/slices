import Pass97.ScalarBounds
import Subcubic.MertensRankinWindowBudgets

namespace Subcubic.Pass98
open Pass95 Pass96 Pass97 Oppermann

/-- Transport a Rankin divisor-sum coefficient over an interval in log X. -/
theorem rankin_scale {x a s L E c B : ℝ} (hx : 1 ≤ x) (ha : 0<a) (hs : 2≤s)
    (hz : 100000 ≤ (X x)^a) (hL : 0<L) (hlog : L ≤ Real.log (X x))
    (hδ : 0 < 5/9-a*s) (hdec : 1 < (5/9-a*s)*L)
    (he : Real.exp (-((5/9-a*s)*L)) ≤ E) (hc : 0≤c)
    (hB : (9/4)*c*((444445/1000000)*(4/9)*E*L) ≤ B) :
    c*((X x)^a)^s ≤ B*countScale x := by
  have hbase : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL
  have hv : Real.exp L ≤ X x := (Real.exp_le_exp.mpr hlog).trans_eq
    (Real.exp_log (Real.rpow_pos_of_pos (by linarith : 0<x) _))
  have hh := remainder_bound (N := Real.exp L) hx hbase hv ha hs hz hL.le
    (Real.log_exp L).ge (Real.log_exp L).le hδ hdec he (le_refl _)
  have hscale : 0 ≤ countScale x := by
    unfold countScale; exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (by linarith) _).le)
      (hL.le.trans hlog)
  have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num : (0:ℝ)≤9/4) hc)
  have hh'' := mul_le_mul_of_nonneg_right hB hscale
  nlinarith only [hh', hh'', hc]

end Subcubic.Pass98
