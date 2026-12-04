import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Real.Pi.Bounds

/-! The explicit interior frequency profile used in the majorant energy
calculation. The raw quotient below is used on (0,1); its totalized values
at zero and one are not the continuous endpoint extension. -/
namespace TwinBrunSieve
open Set

noncomputable def vaalerJhatCore (v : ℝ) : ℝ :=
  Real.pi*v*(1-v)*(Real.cos (Real.pi*v)/Real.sin (Real.pi*v))+v

noncomputable def vaalerJhatSlope (v : ℝ) : ℝ :=
  1+Real.pi*(1-2*v)*(Real.cos (Real.pi*v)/Real.sin (Real.pi*v))-
    Real.pi^2*v*(1-v)/(Real.sin (Real.pi*v))^2

/-- There is no singular denominator in the open frequency interval. -/
theorem vaaler_sin_pos {v : ℝ} (hv : v ∈ Ioo 0 1) :
    0 < Real.sin (Real.pi*v) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos Real.pi_pos hv.1
  · nlinarith [Real.pi_pos, hv.2]

/-- The derivative of the scaled cotangent quotient, directly from sine and cosine. -/
theorem vaaler_cot_deriv {v : ℝ} (hv : v ∈ Ioo 0 1) :
    HasDerivAt (fun u : ℝ => Real.cos (Real.pi*u)/Real.sin (Real.pi*u))
      (-Real.pi/(Real.sin (Real.pi*v))^2) v := by
  have hn := ne_of_gt (vaaler_sin_pos hv)
  have h := (hasDerivAt_id v).const_mul Real.pi
  convert h.cos.div h.sin hn using 1
  dsimp only [id_eq, mul_one]
  congr 1
  linear_combination Real.pi * (Real.sin_sq_add_cos_sq (Real.pi*v))

/-- The formula used by the numerical generator is the actual derivative. -/
theorem vaalerJhatCore_hasDerivAt {v : ℝ} (hv : v ∈ Ioo 0 1) :
    HasDerivAt vaalerJhatCore (vaalerJhatSlope v) v := by
  have hi := hasDerivAt_id v
  have h := ((((hi.const_mul Real.pi).mul (hi.const_sub 1)).mul
    (vaaler_cot_deriv hv)).add hi)
  convert h using 1
  dsimp [vaalerJhatSlope]
  ring

theorem vaalerJhatCore_deriv {v : ℝ} (hv : v ∈ Ioo 0 1) :
    deriv vaalerJhatCore v = vaalerJhatSlope v :=
  (vaalerJhatCore_hasDerivAt hv).deriv

theorem vaalerJhatCore_continuousOn : ContinuousOn vaalerJhatCore (Ioo 0 1) := by
  intro v hv
  exact (vaalerJhatCore_hasDerivAt hv).continuousAt.continuousWithinAt

/-- Exact complement symmetry of the displayed quotient expression. -/
theorem vaalerJhatCore_reflect (v : ℝ) :
    vaalerJhatCore (1-v) = 1-vaalerJhatCore v := by
  have h : Real.pi*(1-v) = Real.pi-Real.pi*v := by ring
  simp only [vaalerJhatCore, h, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

theorem vaalerJhatSlope_reflect (v : ℝ) :
    vaalerJhatSlope (1-v) = vaalerJhatSlope v := by
  have h : Real.pi*(1-v) = Real.pi-Real.pi*v := by ring
  simp only [vaalerJhatSlope, h, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

/-- Reflection identity for the actual derivative, not just a named formula. -/
theorem vaalerJhatCore_deriv_reflect {v : ℝ} (hv : v ∈ Ioo 0 1) :
    deriv vaalerJhatCore (1-v) = deriv vaalerJhatCore v := by
  rw [vaalerJhatCore_deriv (by constructor <;> linarith [hv.1,hv.2]),
    vaalerJhatCore_deriv hv, vaalerJhatSlope_reflect]

theorem vaalerJhatCore_half : vaalerJhatCore (1/2) = 1/2 := by
  simp only [vaalerJhatCore, show Real.pi*(1/2) = Real.pi/2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

theorem vaalerJhatSlope_half : vaalerJhatSlope (1/2) = 1-Real.pi^2/4 := by
  simp only [vaalerJhatSlope, show Real.pi*(1/2) = Real.pi/2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num
  ring

theorem vaalerJhatCore_deriv_half : deriv vaalerJhatCore (1/2) = 1-Real.pi^2/4 := by
  rw [vaalerJhatCore_deriv (by norm_num), vaalerJhatSlope_half]

/-- This exact endpoint value exceeds -4, contrary to the stated manuscript range. -/
theorem vaalerJhatCore_deriv_div_half :
    deriv vaalerJhatCore (1/2)/(1/2) = 2-Real.pi^2/2 := by
  rw [vaalerJhatCore_deriv_half]
  ring

theorem vaalerJhatCore_deriv_div_half_gt_neg_four :
    -4 < deriv vaalerJhatCore (1/2)/(1/2) := by
  rw [vaalerJhatCore_deriv_div_half]
  have hu := Real.pi_lt_d2
  have hp := Real.pi_pos
  nlinarith [sq_nonneg (Real.pi-(315/100 : ℝ))]

/-- The proposed upper bound -4 cannot hold on the stated closed half interval. -/
theorem not_vaalerJhatCore_deriv_div_le_neg_four :
    ¬ (∀ v ∈ Ioc (0 : ℝ) (1/2), deriv vaalerJhatCore v/v ≤ -4) := by
  intro h
  exact not_le_of_gt vaalerJhatCore_deriv_div_half_gt_neg_four (h (1/2) (by norm_num))

/-- The quotient expression in the supplied numerical generator agrees with
Lean's derivative on the entire nonsingular interval. -/
theorem vaalerJhatSlope_generator {v : ℝ} (hv : v ∈ Ioo 0 1) :
    vaalerJhatSlope v = 1+
      (Real.pi*(1-2*v)*(2*Real.sin (Real.pi*v)*Real.cos (Real.pi*v))-
        2*Real.pi^2*v*(1-v))/(2*(Real.sin (Real.pi*v))^2) := by
  have hn := ne_of_gt (vaaler_sin_pos hv)
  unfold vaalerJhatSlope
  field_simp
  ring

theorem vaalerJhatSlope_continuousOn : ContinuousOn vaalerJhatSlope (Ioo 0 1) := by
  intro v hv
  apply ContinuousAt.continuousWithinAt
  unfold vaalerJhatSlope
  have hn := ne_of_gt (vaaler_sin_pos hv)
  fun_prop (disch := simp [hn])

end TwinBrunSieve
