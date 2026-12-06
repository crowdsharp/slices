import JacobsthalFormal.PerronTriangleMellinV224

/-! Evaluation of the infinite-height smoothed Perron kernel by Mellin inversion,
including the transition point. No contour or inverse-transform formula is assumed. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory
noncomputable section

theorem perronTriangle_verticalIntegrable {σ : ℝ} (hσ : 1 ≤ σ) :
    Complex.VerticalIntegrable (mellin perronTriangle) σ := by
  have hm := smoothedPerronMultiplier_integrable hσ (show (0 : ℝ) < 1 by norm_num)
  change Integrable (fun t => mellin perronTriangle (perronVertical σ t))
  convert hm using 1
  ext t
  rw [perronTriangle_mellin (by simp; linarith)]
  simp [smoothedPerronMultiplier]

private theorem inverse_triangle_integrand {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y) (t : ℝ) :
    ((y⁻¹ : ℝ) : ℂ)^(-perronVertical σ t) •
        mellin perronTriangle (perronVertical σ t) = smoothedPerronMultiplier σ y t := by
  have he : ((y⁻¹ : ℝ) : ℂ)^(-perronVertical σ t) =
      Complex.exp (perronVertical σ t * (Real.log y : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hy.ne')),
      ← Complex.ofReal_log (inv_nonneg.mpr hy.le), Real.log_inv]
    congr 1
    push_cast
    ring
  rw [he, perronTriangle_mellin (by simp; linarith), smul_eq_mul,
    smoothedPerronMultiplier, mul_one_div]

/-- The continuous endpoint y=1 is included in the exact inverse formula. -/
theorem smoothedPerronKernel_eq_max {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y) :
    smoothedPerronKernel σ y = (max (1-y⁻¹) 0 : ℝ) := by
  have hi := mellinInv_mellin_eq σ perronTriangle (inv_pos.mpr hy)
    (perronTriangle_mellinConvergent (by simpa using (show 0 < σ by linarith)))
    (perronTriangle_verticalIntegrable hσ) (perronTriangle_continuous.continuousAt)
  have he : mellinInv σ (mellin perronTriangle) y⁻¹ = smoothedPerronKernel σ y := by
    rw [mellinInv, smoothedPerronKernel]
    simp only [one_div, Complex.real_smul, Complex.ofReal_inv]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by
      simpa only [perronVertical, Complex.ofReal_inv] using inverse_triangle_integrand hσ hy t)
  rw [he] at hi
  exact hi

theorem smoothedPerronKernel_eq_zero {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 0 < y) (hy1 : y ≤ 1) :
    smoothedPerronKernel σ y = 0 := by
  rw [smoothedPerronKernel_eq_max hσ hy, max_eq_right]
  · rfl
  · have h := (one_le_inv₀ hy).mpr hy1
    linarith

theorem smoothedPerronKernel_eq_one_sub_inv {σ y : ℝ} (hσ : 1 ≤ σ) (hy : 1 ≤ y) :
    smoothedPerronKernel σ y = (1-y⁻¹ : ℝ) := by
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  rw [smoothedPerronKernel_eq_max hσ hy0, max_eq_left]
  have h := (inv_le_one₀ hy0).mpr hy
  linarith

end
end JacobsthalFormal
