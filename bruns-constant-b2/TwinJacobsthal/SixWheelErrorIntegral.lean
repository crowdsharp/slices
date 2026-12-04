import TwinJacobsthal.StrictAbelSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory Filter Set
namespace TwinJacobsthal
noncomputable section

def D6Remainder (x : ℝ) : ℝ := D6 x-D6LogMain x
def D6ErrorDensity (x : ℝ) : ℝ := D6Remainder x/x^2

theorem measurable_D6LogMain : Measurable D6LogMain := by
  exact ((measurable_id.mul Real.measurable_log).div_const 9).add
    (measurable_const.mul measurable_id)

theorem measurable_D6ErrorDensity : Measurable D6ErrorDensity := by
  exact ((measurable_contourSum d6Arithmetic).sub measurable_D6LogMain).div
    (measurable_id.pow_const 2)

theorem sqrt_div_square_eq_rpow {x : ℝ} (hx : 0<x) :
    Real.sqrt x/x^2=x^(-(3/2):ℝ) := by
  rw [show (-(3/2):ℝ)=1/2-2 by norm_num,Real.rpow_sub hx,
    ← Real.sqrt_eq_rpow]
  norm_num

theorem D6ErrorDensity_bound {x : ℝ} (hx : 1≤x) :
    |D6ErrorDensity x|≤(44/9)*x^(-(3/2):ℝ) := by
  have hx0 : 0<x := by linarith
  rw [D6ErrorDensity,abs_div,abs_of_pos (sq_pos_of_pos hx0)]
  calc
    _ ≤ ((44/9)*Real.sqrt x)/x^2 :=
      div_le_div_of_nonneg_right (D6_log_error_sqrt hx) (sq_nonneg x)
    _ = (44/9)*x^(-(3/2):ℝ) := by rw [mul_div_assoc,sqrt_div_square_eq_rpow hx0]

theorem integrableOn_D6ErrorDensity {a : ℝ} (ha : 1≤a) :
    IntegrableOn D6ErrorDensity (Ioi a) := by
  have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1)
    (by linarith : 0<a)).const_mul (44/9:ℝ)
  apply h.mono' measurable_D6ErrorDensity.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [Real.norm_eq_abs] using D6ErrorDensity_bound (ha.trans ht.le)

theorem integral_inverse_sqrt_cube {x : ℝ} (hx : 0<x) :
    (∫ t : ℝ in Ioi x,t^(-(3/2):ℝ))=2/Real.sqrt x := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hx]
  norm_num
  rw [show (-(1/2):ℝ)= -(1/2) by rfl,Real.rpow_neg hx.le,← Real.sqrt_eq_rpow]
  ring

theorem D6ErrorDensity_tail_bound {x : ℝ} (hx : 1≤x) :
    |∫ t in Ioi x,D6ErrorDensity t|≤(88/9)/Real.sqrt x := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1)
    (by linarith : 0<x)).const_mul (44/9:ℝ)
  have h := norm_integral_le_of_norm_le hi (show ∀ᵐ t ∂volume.restrict (Ioi x),
      ‖D6ErrorDensity t‖≤(44/9)*t^(-(3/2):ℝ) from by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Real.norm_eq_abs] using D6ErrorDensity_bound (hx.trans ht.le))
  rw [integral_const_mul,integral_inverse_sqrt_cube (by linarith)] at h
  calc
    _ ≤ (44/9)*(2/Real.sqrt x) := by simpa only [Real.norm_eq_abs] using h
    _ = _ := by ring

/-- Splitting the absolutely convergent error integral at any real x>=1. -/
theorem D6ErrorDensity_split {x : ℝ} (hx : 1≤x) :
    (∫ t in Ioi (1:ℝ),D6ErrorDensity t)=
      (∫ t in Ioc 1 x,D6ErrorDensity t)+(∫ t in Ioi x,D6ErrorDensity t) := by
  rw [← Ioc_union_Ioi_eq_Ioi hx]
  apply setIntegral_union
  · exact Set.disjoint_left.mpr (fun t h1 h2 => (not_lt_of_ge h1.2) h2)
  · exact measurableSet_Ioi
  · exact (integrableOn_D6ErrorDensity (le_refl 1)).mono_set Ioc_subset_Ioi_self
  · exact integrableOn_D6ErrorDensity hx

end
end TwinJacobsthal
