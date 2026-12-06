import JacobsthalFormal.ExponentialSoundness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option maxHeartbeats 4000000

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators
noncomputable section

def oddLogSum (w : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, w^(2*i+1)/(2*i+1)

/-- Exact cancellation of the even powers in the two degree-20 log polynomials. -/
theorem log_polynomial_difference (w : ℝ) :
    (∑ i ∈ Finset.range 20, w^(i+1)/(i+1)) -
    (∑ i ∈ Finset.range 20, (-w)^(i+1)/(i+1)) = 2*oddLogSum w 10 := by
  norm_num [oddLogSum, Finset.sum_range_succ]
  ring

/-- The positive odd-power logarithm polynomial has a one-unit fixed-point tail bound. -/
theorem oddLogSum_bounds {w : ℝ} (hw : 0 ≤ w) (hw50 : w ≤ 1/50) :
    2*oddLogSum w 10 ≤ Real.log (1+w)-Real.log (1-w) ∧
    Real.log (1+w)-Real.log (1-w) ≤ 2*oddLogSum w 10 + 1/(ivScale:ℝ) := by
  have hw1 : |w| < 1 := by rw [abs_of_nonneg hw]; linarith
  have hn1 : |-w| < 1 := by simpa using hw1
  have hspos := Real.hasSum_pow_div_log_of_abs_lt_one hw1
  have hsneg := Real.hasSum_pow_div_log_of_abs_lt_one hn1
  have hs : HasSum (fun i : ℕ => w^(i+1)/(i+1) - (-w)^(i+1)/(i+1))
      (Real.log (1+w)-Real.log (1-w)) := by
    convert hspos.sub hsneg using 1 <;> simp <;> ring
  have hnonneg (i : ℕ) : 0 ≤ w^(i+1)/(i+1) - (-w)^(i+1)/(i+1) := by
    have hp : (-w)^(i+1) ≤ w^(i+1) := by
      calc
        (-w)^(i+1) ≤ |(-w)^(i+1)| := le_abs_self _
        _ = w^(i+1) := by simp [abs_of_nonneg hw]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right hp (by positivity))
  have hlo := hs.summable.sum_le_tsum (Finset.range 20) (fun i _ => hnonneg i)
  rw [hs.tsum_eq, Finset.sum_sub_distrib, log_polynomial_difference] at hlo
  refine ⟨hlo, ?_⟩
  have hp := Real.abs_log_sub_add_sum_range_le hw1 20
  have hn := Real.abs_log_sub_add_sum_range_le hn1 20
  simp only [abs_of_nonneg hw, abs_neg, sub_neg_eq_add] at hp hn
  have he := log_polynomial_difference w
  have hr : 2*w^21/(1-w) ≤ 1/(ivScale:ℝ) := by
    calc
      2*w^21/(1-w) ≤ 2*(1/50:ℝ)^21/(1-1/50) := by gcongr
      _ ≤ 1/(ivScale:ℝ) := by norm_num [ivScale]
  have hp' := (abs_le.mp hp).1
  have hn' := (abs_le.mp hn).2
  have hr' : 2*(w^21/(1-w)) ≤ 1/(ivScale:ℝ) := by simpa only [mul_div_assoc] using hr
  norm_num only at hp' hn'
  linarith only [he,hp',hn',hr']

theorem log_from_ratio {y : ℝ} (hy : 1 ≤ y) :
    Real.log (1+(y-1)/(y+1))-Real.log (1-(y-1)/(y+1)) = Real.log y := by
  have hy0 : 0 < y := by linarith
  have hd : y+1 ≠ 0 := by linarith
  have hm : 1-(y-1)/(y+1) ≠ 0 := by
    rw [show 1-(y-1)/(y+1) = 2/(y+1) by field_simp [hd] <;> ring]
    exact div_ne_zero (by norm_num) hd
  have hp : 1+(y-1)/(y+1) ≠ 0 := by
    rw [show 1+(y-1)/(y+1) = (2*y)/(y+1) by field_simp [hd] <;> ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) hy0.ne') hd
  rw [← Real.log_div hp hm]
  congr 1
  field_simp <;> ring

/-- The two-unit upper padding used by the logarithm implementation is adequate. -/
theorem encloses_log_padding {w : ℝ} {ser : NIV} (hw : 0 ≤ w) (hw50 : w ≤ 1/50)
    (hs : Encloses ser (oddLogSum w 10)) :
    Encloses (⟨2*ser.lo, 2*ser.hi+2⟩ : NIV) (Real.log (1+w)-Real.log (1-w)) := by
  have h := oddLogSum_bounds hw hw50
  have hp := scale_pos
  have he : (1/(ivScale:ℝ))*ivScale=1 := div_mul_cancel₀ 1 hp.ne'
  dsimp [Encloses] at hs ⊢
  push_cast
  constructor <;> nlinarith [h.1,h.2,hs.1,hs.2]

end
end JacobsthalFormal
