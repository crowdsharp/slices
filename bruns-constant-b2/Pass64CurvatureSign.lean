import Pass62CurvatureMass

namespace TwinBrunSieve.Certificate64
open Set MeasureTheory
open Certificate48 Certificate49 Certificate55 Certificate56 Certificate62

private noncomputable def H (v : ℝ) :=
  Real.pi^2*v*(1-v)-3*(Real.sin (Real.pi*v))^2

private noncomputable def F (v : ℝ) :=
  Real.pi*(1-2*v)*Real.sin (Real.pi*v)+Real.cos (Real.pi*v)*(Real.sin (Real.pi*v))^2-
    Real.pi^2*v*(1-v)*Real.cos (Real.pi*v)

private theorem H_left {v : ℝ} (hv : v ∈ Icc 0 (1/4)) : 0 ≤ H v := by
  have hv0 := hv.1
  have hx : 0 ≤ Real.pi*v := by positivity
  have hs := Real.abs_sin_le_abs (x := Real.pi*v)
  rw [abs_of_nonneg hx] at hs
  have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hs2
  unfold H
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg Real.pi) hv0) (show 0 ≤ 1-4*v by linarith [hv.2])]

private theorem H_right : AntitoneOn H (Icc (1/4) (1/2)) := by
  have hd (v : ℝ) : HasDerivAt H (Real.pi^2*(1-2*v)-3*Real.pi*Real.sin (2*(Real.pi*v))) v := by
    unfold H
    convert ((((hasDerivAt_id v).const_mul (Real.pi^2)).mul ((hasDerivAt_id v).const_sub 1)).sub
      (((((hasDerivAt_id v).const_mul Real.pi).sin).pow 2).const_mul 3)) using 1
    rw [Real.sin_two_mul]; dsimp; ring
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun v _ => (hd v).continuousAt.continuousWithinAt
  · exact fun v _ => (hd v).differentiableAt.differentiableWithinAt
  · intro v hv
    have hv' : v ∈ Icc (1/4 : ℝ) (1/2) := interior_subset hv
    rw [(hd v).deriv]
    have hu : 0 ≤ Real.pi*(1-2*v) := mul_nonneg Real.pi_pos.le (by linarith [hv'.2])
    have hb : Real.pi*(1-2*v) ≤ Real.pi/2 := by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hv'.1)]
    have h := Real.mul_le_sin hu hb
    rw [show Real.pi*(1-2*v) = Real.pi-2*(Real.pi*v) by ring,Real.sin_pi_sub] at h
    have he : 2/Real.pi*(Real.pi-2*(Real.pi*v)) = 2*(1-2*v) := by field_simp; ring
    rw [he] at h
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le,
      mul_nonneg (mul_nonneg Real.pi_pos.le (show 0 ≤ 6-Real.pi by linarith [Real.pi_lt_four])) (show 0 ≤ 1-2*v by linarith [hv'.2])]

private theorem F_deriv (v : ℝ) : HasDerivAt F (Real.pi*Real.sin (Real.pi*v)*H v) v := by
  have d := hasDerivAt_id v
  have p := d.const_mul Real.pi
  have a := (((d.const_mul 2).const_sub 1).const_mul Real.pi).mul p.sin
  have b := p.cos.mul (p.sin.pow 2)
  have c := ((d.const_mul (Real.pi^2)).mul (d.const_sub 1)).mul p.cos
  unfold F H
  convert (a.add b).sub c using 1
  dsimp
  linear_combination -2*Real.pi*Real.sin (Real.pi*v)*(Real.sin_sq_add_cos_sq (Real.pi*v))

private theorem F_nonneg {v : ℝ} (hv : v ∈ Icc 0 (1/2)) : 0 ≤ F v := by
  have hs {u : ℝ} (hu : u ∈ Icc 0 (1/2)) : 0 ≤ Real.pi*Real.sin (Real.pi*u) := by
    apply mul_nonneg Real.pi_pos.le
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le hu.1
    · nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ 1-u by linarith [hu.2])]
  by_cases h : 0 ≤ H v
  · have hm : MonotoneOn F (Icc 0 v) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun u _ => (F_deriv u).continuousAt.continuousWithinAt
      · exact fun u _ => (F_deriv u).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Icc 0 v := interior_subset hu
        rw [(F_deriv u).deriv]
        apply mul_nonneg (hs ⟨hu'.1,hu'.2.trans hv.2⟩)
        by_cases hq : u ≤ 1/4
        · exact H_left ⟨hu'.1,hq⟩
        · exact h.trans (H_right ⟨by linarith,hu'.2.trans hv.2⟩ ⟨by linarith [hu'.2],hv.2⟩ hu'.2)
    simpa [F] using hm ⟨le_rfl,hv.1⟩ ⟨hv.1,le_rfl⟩ hv.1
  · have hvq : 1/4 ≤ v := by
      by_contra! hh
      exact h (H_left ⟨hv.1,hh.le⟩)
    have hm : AntitoneOn F (Icc v (1/2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun u _ => (F_deriv u).continuousAt.continuousWithinAt
      · exact fun u _ => (F_deriv u).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Icc v (1/2 : ℝ) := interior_subset hu
        rw [(F_deriv u).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (hs ⟨hv.1.trans hu'.1,hu'.2⟩)
          ((H_right ⟨hvq,hv.2⟩ ⟨hvq.trans hu'.1,hu'.2⟩ hu'.1).trans (lt_of_not_ge h).le)
    have hz : F (1/2) = 0 := by
      unfold F
      rw [show Real.pi*(1/2)=Real.pi/2 by ring,Real.cos_pi_div_two]
      ring
    rw [← hz]
    exact hm ⟨le_rfl,hv.2⟩ ⟨hv.2,le_rfl⟩ hv.2

theorem curvature_nonpos_left {v : ℝ} (hv : v ∈ Ioc 0 (1/2)) : profileCurvature v ≤ 0 := by
  have hs := vaaler_sin_pos (show v ∈ Ioo 0 1 from ⟨hv.1,by linarith [hv.2]⟩)
  have he : profileCurvature v*(Real.sin (Real.pi*v))^3 = -2*Real.pi*F v := by
    unfold profileCurvature vaalerJhatSlope F
    field_simp [hs.ne']
    linear_combination (2*Real.pi^2*(2*v-1)*(Real.sin (Real.pi*v))^5)*(Real.sin_sq_add_cos_sq (Real.pi*v))
  apply nonpos_of_mul_nonpos_left (b := (Real.sin (Real.pi*v))^3) _ (pow_pos hs 3)
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (F_nonneg (Ioc_subset_Icc_self hv))

theorem curvatureMass_exact : curvatureMass = Real.pi^2/2-2 := by
  rw [curvatureMass_eq_twice_half]
  have he : (∫ v in (0 : ℝ)..(1/2), |profileCurvature v|) =
      ∫ v in (0 : ℝ)..(1/2), -profileCurvature v := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with v hv
    exact abs_of_nonpos (curvature_nonpos_left (by simpa using hv))
  rw [he,intervalIntegral.integral_neg,curvature_half_integral]
  ring

end TwinBrunSieve.Certificate64
