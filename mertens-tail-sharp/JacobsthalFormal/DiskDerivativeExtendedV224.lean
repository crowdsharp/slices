import JacobsthalFormal.ZetaZeroFreeStripV224
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped Topology
noncomputable section

private theorem halfPlaneTransform_den_ne {u : ℂ} {A : ℝ}
    (hA : 0 < A) (hu : u.re < A) : ((2*A:ℝ):ℂ)-u ≠ 0 := by
  intro he
  have hr := congrArg Complex.re he
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hr
  linarith

/-- Schwarz's lemma gives the needed interior extended norm bound for a normalized
analytic function whose real part is bounded above. -/
theorem disk_realPart_norm_bound_extended {P : ℂ → ℂ} {c z : ℂ} {A : ℝ}
    (hA : 0 < A) (hP : DifferentiableOn ℂ P (ball c (5/4))) (hPc : P c = 0)
    (hRe : ∀ w ∈ ball c (5/4), (P w).re < A)
    (hz : z ∈ closedBall c (19/16)) : ‖P z‖ ≤ 38*A := by
  let q : ℂ → ℂ := fun w => P w/((2*A:ℝ)-P w)
  have hden : ∀ w ∈ ball c (5/4), ((2*A:ℝ):ℂ)-P w ≠ 0 :=
    fun w hw => halfPlaneTransform_den_ne hA (hRe w hw)
  have hq : DifferentiableOn ℂ q (ball c (5/4)) :=
    hP.div ((differentiableOn_const _).sub hP) hden
  have hqc : q c = 0 := by simp [q, hPc]
  have hmap : MapsTo q (ball c (5/4)) (ball (q c) 1) := by
    intro w hw
    rw [hqc, mem_ball_zero_iff]
    exact halfPlaneTransform_norm_lt hA (hRe w hw)
  have hzin : z ∈ ball c (5/4) := closedBall_subset_ball (by norm_num) hz
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hq
    (fun _ hw => ball_subset_closedBall (hmap hw)) hzin
  rw [hqc, dist_zero_right, dist_eq_norm] at hsch
  have hq9 : ‖q z‖ ≤ 19/20 := by
    have hzr := mem_closedBall_iff_norm.mp hz
    norm_num only [show (1:ℝ)/(5/4)=4/5 by norm_num] at hsch
    linarith
  have he : P z = q z*(((2*A:ℝ):ℂ)-P z) :=
    (div_mul_cancel₀ (P z) (hden z hzin)).symm
  have hn := congrArg norm he
  rw [norm_mul] at hn
  have hconstant : ‖((2*A:ℝ):ℂ)‖ = 2*A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hb : ‖((2*A:ℝ):ℂ)-P z‖ ≤ 2*A+‖P z‖ := by
    simpa only [hconstant] using norm_sub_le (((2*A:ℝ):ℂ)) (P z)
  have h1 := mul_le_mul_of_nonneg_left hb (norm_nonneg (q z))
  have h2 := mul_le_mul_of_nonneg_right hq9 (show 0 ≤ 2*A+‖P z‖ by positivity)
  nlinarith

private theorem disk_shift_geometry_extended {c z w : ℂ} (hz : z ∈ closedBall c (9/8))
    (hw : w ∈ closedBall z (1/16)) : w ∈ closedBall c (19/16) := by
  have ht := norm_add_le (w-z) (z-c)
  rw [sub_add_sub_cancel] at ht
  have h1 := mem_closedBall_iff_norm.mp hz
  have h2 := mem_closedBall_iff_norm.mp hw
  apply mem_closedBall_iff_norm.mpr
  linarith

/-- A Cauchy derivative estimate makes the real-part bound quantitative on the radius-9/8 disk. -/
theorem disk_realPart_deriv_bound_extended {P : ℂ → ℂ} {c z : ℂ} {A : ℝ}
    (hA : 0 < A) (hP : DifferentiableOn ℂ P (ball c (5/4))) (hPc : P c = 0)
    (hRe : ∀ w ∈ ball c (5/4), (P w).re < A)
    (hz : z ∈ closedBall c (9/8)) : ‖deriv P z‖ ≤ 608*A := by
  have hd : DiffContOnCl ℂ P (ball z (1/16)) := by
    apply DifferentiableOn.diffContOnCl
    apply hP.mono
    rw [closure_ball z (by norm_num : (1/16:ℝ) ≠ 0)]
    intro w hw
    exact closedBall_subset_ball (by norm_num) (disk_shift_geometry_extended hz hw)
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ)<1/16) hd (C := 38*A)
    (fun w hw => disk_realPart_norm_bound_extended hA hP hPc hRe
      (disk_shift_geometry_extended hz (sphere_subset_closedBall hw)))
  convert h using 1 <;> ring

end
end JacobsthalFormal
