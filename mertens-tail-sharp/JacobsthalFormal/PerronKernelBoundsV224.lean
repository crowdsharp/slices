import JacobsthalFormal.ZetaDirichletPhaseV224
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! An absolutely integrable smoothed Perron kernel. The exponential convention
is x^s = exp(s log x); all applications below have x > 0. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory
noncomputable section

def perronVertical (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I

@[simp] theorem perronVertical_re (σ t : ℝ) : (perronVertical σ t).re = σ := by
  simp [perronVertical]

@[simp] theorem perronVertical_im (σ t : ℝ) : (perronVertical σ t).im = t := by
  simp [perronVertical]

def smoothedPerronMultiplier (σ x t : ℝ) : ℂ :=
  Complex.exp (perronVertical σ t * (Real.log x : ℂ)) /
    (perronVertical σ t * (perronVertical σ t + 1))

theorem perronVertical_continuous (σ : ℝ) : Continuous (perronVertical σ) := by
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

theorem perronVertical_denominator_ne_zero {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    perronVertical σ t * (perronVertical σ t + 1) ≠ 0 := by
  apply mul_ne_zero
  · intro h
    have := congrArg Complex.re h
    simp only [perronVertical_re, Complex.zero_re] at this
    linarith
  · intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, perronVertical_re, Complex.one_re, Complex.zero_re] at this
    linarith

/-- Quadratic decay in height, with no loss depending on the height. -/
theorem perronVertical_denominator_norm_lower {σ : ℝ} (hσ : 1 ≤ σ) (t : ℝ) :
    1 + t^2 ≤ ‖perronVertical σ t * (perronVertical σ t + 1)‖ := by
  have hsq : ‖perronVertical σ t‖^2 = σ^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hsq' : ‖perronVertical σ t + 1‖^2 = (σ+1)^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hn : ‖perronVertical σ t‖ ≤ ‖perronVertical σ t + 1‖ := by
    nlinarith [norm_nonneg (perronVertical σ t), norm_nonneg (perronVertical σ t + 1)]
  rw [norm_mul]
  have hm := mul_le_mul_of_nonneg_left hn (norm_nonneg (perronVertical σ t))
  nlinarith

theorem smoothedPerronMultiplier_continuous {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Continuous (smoothedPerronMultiplier σ x) := by
  exact ((perronVertical_continuous σ).mul continuous_const).cexp.div
    ((perronVertical_continuous σ).mul ((perronVertical_continuous σ).add continuous_const))
    (perronVertical_denominator_ne_zero hσ)

theorem smoothedPerronMultiplier_norm_bound {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x)
    (t : ℝ) :
    ‖smoothedPerronMultiplier σ x t‖ ≤ x^σ * (1+t^2)⁻¹ := by
  have he : ‖Complex.exp (perronVertical σ t * (Real.log x : ℂ))‖ = x^σ := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos hx]
    simp [Complex.mul_re, mul_comm]
  rw [smoothedPerronMultiplier, norm_div, he, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (by positivity)
    (perronVertical_denominator_norm_lower hσ t)

theorem smoothedPerronMultiplier_integrable {σ x : ℝ} (hσ : 1 ≤ σ) (hx : 0 < x) :
    Integrable (smoothedPerronMultiplier σ x) := by
  exact (integrable_inv_one_add_sq.const_mul (x^σ)).mono'
    (smoothedPerronMultiplier_continuous (by linarith) x).aestronglyMeasurable
    (ae_of_all _ (smoothedPerronMultiplier_norm_bound hσ hx))

/-- The normalized infinite vertical kernel, before evaluating its inverse transform. -/
def smoothedPerronKernel (σ x : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, smoothedPerronMultiplier σ x t

end
end JacobsthalFormal
