import TwinBrunSieve.VaalerProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Strict monotonicity of the explicit Vaaler interior profile. This proves
one of the monotonicity inputs used by the numerical energy calculation;
monotonicity of the derivative divided by the frequency is separate. -/
namespace TwinBrunSieve
open Set

/-- The derivative is strictly negative on the left half of its domain. -/
theorem vaalerJhatSlope_neg_half {v : ℝ} (hv : 0 < v) (hhalf : v ≤ 1/2) :
    vaalerJhatSlope v < 0 := by
  have hv1 : v < 1 := by linarith
  have hs := vaaler_sin_pos ⟨hv,hv1⟩
  have hn := ne_of_gt hs
  have hx := mul_pos Real.pi_pos hv
  have hsin := Real.sin_lt hx
  have hc := Real.cos_le_one (Real.pi*v)
  have hsc : Real.sin (Real.pi*v)*Real.cos (Real.pi*v) < Real.pi*v := by
    calc
      _ ≤ Real.sin (Real.pi*v)*1 := mul_le_mul_of_nonneg_left hc hs.le
      _ < Real.pi*v := by simpa using hsin
  have hprod := mul_le_mul_of_nonneg_left hsc.le
    (mul_nonneg Real.pi_pos.le (by linarith : 0 ≤ 1-2*v))
  have hsq := mul_pos (sub_pos.mpr hsin) (add_pos hx hs)
  have he : vaalerJhatSlope v*(Real.sin (Real.pi*v))^2 =
      (Real.sin (Real.pi*v))^2+
        Real.pi*(1-2*v)*Real.sin (Real.pi*v)*Real.cos (Real.pi*v)-
        Real.pi^2*v*(1-v) := by
    unfold vaalerJhatSlope
    field_simp
    ring
  have hneg : vaalerJhatSlope v*(Real.sin (Real.pi*v))^2 < 0 := by
    rw [he]
    nlinarith [hprod,hsq]
  by_contra h
  have hp := mul_nonneg (le_of_not_gt h) (sq_nonneg (Real.sin (Real.pi*v)))
  linarith

/-- Reflection supplies strict negativity on the complete open interval. -/
theorem vaalerJhatSlope_neg {v : ℝ} (hv : v ∈ Ioo 0 1) : vaalerJhatSlope v < 0 := by
  by_cases hhalf : v ≤ 1/2
  · exact vaalerJhatSlope_neg_half hv.1 hhalf
  · rw [← vaalerJhatSlope_reflect v]
    exact vaalerJhatSlope_neg_half (by linarith [hv.2]) (by linarith)

/-- The actual profile decreases strictly throughout the nonsingular domain. -/
theorem vaalerJhatCore_strictAntiOn : StrictAntiOn vaalerJhatCore (Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1) vaalerJhatCore_continuousOn
  intro v hv
  have hv' : v ∈ Ioo (0 : ℝ) 1 := interior_subset hv
  rw [vaalerJhatCore_deriv hv']
  exact vaalerJhatSlope_neg hv'

/-- The derivative-ratio sign used to clip numerical interval boxes at zero. -/
theorem vaalerJhatCore_deriv_div_neg {v : ℝ} (hv : v ∈ Ioo 0 1) :
    deriv vaalerJhatCore v/v < 0 := by
  rw [vaalerJhatCore_deriv hv]
  exact div_neg_of_neg_of_pos (vaalerJhatSlope_neg hv) hv.1

end TwinBrunSieve
