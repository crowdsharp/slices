import Pass50ShiftFormula
import Mathlib.Data.Real.Sign

namespace TwinBrunSieve.Certificate50
open Set Filter Topology MeasureTheory
open Certificate48 Certificate49

/-- Squared sinc with its continuous value at zero, not a totalized quotient there. -/
noncomputable def sincSquare : ℝ → ℝ :=
  Function.update (fun x => (Real.sin (Real.pi*x))^2/(Real.pi^2*x^2)) 0 1

theorem sincSquare_zero : sincSquare 0 = 1 := by simp [sincSquare]

theorem sincSquare_of_ne {x : ℝ} (hx : x ≠ 0) :
    sincSquare x = (Real.sin (Real.pi*x))^2/(Real.pi^2*x^2) := by
  simp [sincSquare,hx]

theorem sincSquare_nonneg (x : ℝ) : 0 ≤ sincSquare x := by
  by_cases hx : x = 0
  · simp [hx,sincSquare_zero]
  · rw [sincSquare_of_ne hx]; positivity

theorem sincSquare_even (x : ℝ) : sincSquare (-x) = sincSquare x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sincSquare_of_ne (neg_ne_zero.mpr hx),sincSquare_of_ne hx]
    simp only [mul_neg,Real.sin_neg,neg_sq]

theorem sincSquare_le_one (x : ℝ) : sincSquare x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx,sincSquare_zero]
  · rw [sincSquare_of_ne hx]
    apply (div_le_one (by positivity : (0 : ℝ) < Real.pi^2*x^2)).mpr
    nlinarith [Real.sin_sq_le_sq (x := Real.pi*x)]

theorem sincSquare_continuous : Continuous sincSquare := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [sincSquare,continuousAt_update_same]
    have hd : HasDerivAt (fun v : ℝ => Real.sin (Real.pi*v)) Real.pi 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).sin
    have ht : Tendsto (fun v : ℝ => Real.sin (Real.pi*v)/v) (𝓝[≠] 0) (𝓝 Real.pi) := by
      simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using hd.tendsto_slope_zero
    have h := (ht.div_const Real.pi).pow 2
    convert h using 1
    · funext v
      simp only [div_pow,div_div]
      ring
    · simp [Real.pi_ne_zero]
  · have hc : ContinuousAt (fun v : ℝ => (Real.sin (Real.pi*v))^2/(Real.pi^2*v^2)) x := by
      fun_prop (disch := positivity)
    have he : sincSquare =ᶠ[𝓝 x] (fun v => (Real.sin (Real.pi*v))^2/(Real.pi^2*v^2)) := by
      filter_upwards [eventually_ne_nhds hx] with v hv
      exact sincSquare_of_ne hv
    exact hc.congr_of_eventuallyEq he

theorem sincSquare_quadratic_bound (x : ℝ) : x^2*sincSquare x ≤ 1/Real.pi^2 := by
  by_cases hx : x = 0
  · simp only [hx,zero_pow (by norm_num : 2 ≠ 0),zero_mul]
    positivity
  · rw [sincSquare_of_ne hx]
    have he : x^2*((Real.sin (Real.pi*x))^2/(Real.pi^2*x^2)) =
        (Real.sin (Real.pi*x))^2/Real.pi^2 := by field_simp; ring
    rw [he]
    exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)

theorem sincSquare_envelope (x : ℝ) :
    sincSquare x ≤ (1+1/Real.pi^2)/(1+x^2) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 1+x^2)).mpr
  nlinarith [sincSquare_quadratic_bound x,sincSquare_le_one x]

theorem sincSquare_integrable : Integrable sincSquare := by
  apply (integrable_inv_one_add_sq.const_mul (1+1/Real.pi^2)).mono'
    sincSquare_continuous.aestronglyMeasurable
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sincSquare_nonneg x),div_eq_mul_inv] using
    sincSquare_envelope x

end TwinBrunSieve.Certificate50
