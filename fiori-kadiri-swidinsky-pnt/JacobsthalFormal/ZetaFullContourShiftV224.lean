import JacobsthalFormal.PerronRectangleLinearityV224
import JacobsthalFormal.ZetaSmoothedMangoldtV224

/-! The full rectangular contour shift for the actual Perron integrand, with
the numerical pole contribution restored and the arithmetic truncation error. -/
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

/-- Restoring the elementary pole integral to the proved corrected boundary identity. -/
theorem zetaPerronFunction_rectangle_boundary {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    perronRectangleBoundary (zetaPerronFunction x) (zetaContourLeft T) σ T =
      2*(Real.pi : ℂ)*Complex.I*((x : ℂ)/2) := by
  have hf := zetaPerronFunction_rectangleIntegrable hx hσ hT
  have hp : PerronRectangleIntegrable (fun s => ((x : ℂ)/2)/(s-1))
      (zetaContourLeft T) σ T := by
    simpa only [mul_one_div] using
      (rectanglePole_integrable (zetaContourLeft_lt_one T) hσ hT).const_mul ((x : ℂ)/2)
  have h := zetaPerron_corrected_rectangle_boundary hx hσ hT
  rw [perronRectangleBoundary_sub hf hp] at h
  rw [sub_eq_zero] at h
  rw [h]
  have he : (fun s : ℂ => ((x : ℂ)/2)/(s-1)) = (fun s => ((x : ℂ)/2)*(1/(s-1))) := by
    funext s
    ring
  rw [he, perronRectangleBoundary_const_mul,
    rectanglePole_boundary_integral (zetaContourLeft_lt_one T) hσ hT]
  ring

/-- Full finite-height shift of the original, unregularized function. -/
theorem zetaPerronFunction_vertical_shift {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    (∫ t in -T..T, zetaPerronFunction x (perronVertical σ t)) =
      (∫ t in -T..T, zetaPerronFunction x (perronVertical (zetaContourLeft T) t)) +
        2*(Real.pi : ℂ)*((x : ℂ)/2) +
        Complex.I*((∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r (-T))) -
          ∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r T)) := by
  have h := zetaPerronFunction_rectangle_boundary hx hσ hT
  unfold perronRectangleBoundary at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  simp only [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  linear_combination h

def zetaPerronHorizontalCorrection (σ x T : ℝ) : ℂ :=
  Complex.I/(2*(Real.pi : ℂ))*
    ((∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r (-T))) -
      ∫ r in zetaContourLeft T..σ, zetaPerronFunction x (perronVertical r T))

/-- The normalized shift displays the exact main term x/2 and both remaining contour pieces. -/
theorem zetaSmoothedPerronTruncated_shift {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    zetaSmoothedPerronTruncated σ x T = (x : ℂ)/2 +
      zetaSmoothedPerronTruncated (zetaContourLeft T) x T + zetaPerronHorizontalCorrection σ x T := by
  unfold zetaSmoothedPerronTruncated zetaPerronHorizontalCorrection
  simp_rw [← zetaPerronFunction_vertical]
  rw [zetaPerronFunction_vertical_shift hx hσ hT]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- A finite arithmetic sum is approximated by the shifted contour plus its pole term. -/
theorem smoothedMangoldtSum_shifted_perron_approximation {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    ‖(smoothedMangoldtSum x : ℂ) - ((x : ℂ)/2 +
      zetaSmoothedPerronTruncated (zetaContourLeft T) x T + zetaPerronHorizontalCorrection σ x T)‖ ≤
        (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T) := by
  rw [← zetaSmoothedPerronTruncated_shift hx hσ hT]
  exact smoothedMangoldtSum_perron_approximation hσ hx hT

/-- Reduction of the arithmetic error to the actual remaining contour integrals. -/
theorem smoothedMangoldtSum_contour_error_bound {x σ T : ℝ}
    (hx : 0 < x) (hσ : 1 < σ) (hT : 0 < T) :
    ‖(smoothedMangoldtSum x : ℂ)-(x : ℂ)/2‖ ≤
      ‖zetaSmoothedPerronTruncated (zetaContourLeft T) x T‖ +
        ‖zetaPerronHorizontalCorrection σ x T‖ + (2*(σ+1)*x^σ)/((σ-1)^2*Real.pi*T) := by
  let A : ℂ := (smoothedMangoldtSum x : ℂ)
  let c : ℂ := (x : ℂ)/2
  let L := zetaSmoothedPerronTruncated (zetaContourLeft T) x T
  let H := zetaPerronHorizontalCorrection σ x T
  have he : A-c = (A-(c+L+H))+(L+H) := by ring
  have hb := smoothedMangoldtSum_shifted_perron_approximation hx hσ hT
  change ‖A-c‖ ≤ ‖L‖+‖H‖+_
  rw [he]
  have h1 := norm_add_le (A-(c+L+H)) (L+H)
  have h2 := norm_add_le L H
  change ‖A-(c+L+H)‖ ≤ _ at hb
  linarith

end
end JacobsthalFormal
