import JacobsthalFormal.ZetaEulerContinuationV224

/-! Quantitative continuation bounds and explicit disk data for a later local
zero estimate. The disk crosses Re(s)=1 and the pole is removed analytically. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set
open scoped BigOperators
noncomputable section

/-- A quantitative bound for the entire pole-removed function on Re(s)>0. -/
theorem zetaPoleRemoved_sub_one_bound {s : ℂ} (hs : 0 < s.re) :
    ‖zetaPoleRemoved s-1‖ ≤ ‖s-1‖*‖s‖*((s.re+1)/s.re) := by
  rw [← zetaEulerRegularized_eq_poleRemoved hs, zetaEulerRegularized, add_sub_cancel_left]
  have hpow : Summable (fun n : ℕ => (n+1:ℝ)^(-s.re-1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -s.re-1 < -1))
  have hsum := (zetaEulerCell_summable hs).norm.tsum_le_tsum (zetaEulerCell_norm_bound hs)
   (hpow.mul_left (‖s-1‖*‖s‖))
  rw [tsum_mul_left] at hsum
  have he : (∑' n : ℕ, (n+1:ℝ)^(-s.re-1)) = mertensDirichletZeta (s.re+1) := by
    rw [mertensDirichletZeta_shift (by linarith)]
    apply tsum_congr
    intro n
    rw [show -s.re-1 = -(s.re+1) by ring, Real.rpow_neg (by positivity), one_div]
  rw [he] at hsum
  have h := zeta_real_series_upper (σ := s.re+1) (by linarith)
  simp only [add_sub_cancel_right] at h
  exact (norm_tsum_le_tsum_norm (zetaEulerCell_summable hs).norm).trans
    (hsum.trans (mul_le_mul_of_nonneg_left h (by positivity)))

/-- The pole-subtracted zeta function is controlled also for 0<Re(s)<=1. -/
theorem zeta_sub_pole_norm_bound {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    ‖riemannZeta s-1/(s-1)‖ ≤ ‖s‖*((s.re+1)/s.re) := by
  have h := zetaPoleRemoved_sub_one_bound hs
  rw [zetaPoleRemoved, Function.update_of_ne hne] at h
  have hden : s-1 ≠ 0 := sub_ne_zero.mpr hne
  have he : (s-1)*(riemannZeta s-1/(s-1)) = (s-1)*riemannZeta s-1 := by
    field_simp <;> ring
  rw [← he, norm_mul, mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hden)).mp h

/-- Explicit growth bound for the actual zeta function throughout Re(s)>0, off its pole. -/
theorem zeta_norm_upper_positive_re {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1/‖s-1‖+‖s‖*((s.re+1)/s.re) := by
  have h := norm_add_le (riemannZeta s-1/(s-1)) (1/(s-1))
  rw [sub_add_cancel] at h
  have hi : ‖(1:ℂ)/(s-1)‖ = 1/‖s-1‖ := by simp
  rw [hi] at h
  linarith [zeta_sub_pole_norm_bound hs hne]

private theorem disk_geometry (t : ℝ) {w : ℂ}
    (hw : w ∈ Metric.closedBall ((2:ℂ)+Complex.I*t) (3/2)) :
    (1/2:ℝ) ≤ w.re ∧ ‖w‖ ≤ |t|+4 ∧ ‖w-1‖ ≤ |t|+3 := by
  have hd : ‖w-((2:ℂ)+Complex.I*t)‖ ≤ 3/2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have hc : ‖(2:ℂ)+Complex.I*t‖ ≤ 2+|t| := by
    simpa using norm_add_le (2:ℂ) (Complex.I*t)
  have hc1 : ‖((2:ℂ)+Complex.I*t)-1‖ ≤ 1+|t| := by
    have he : ((2:ℂ)+Complex.I*t)-1 = 1+Complex.I*t := by ring
    rw [he]
    simpa using norm_add_le (1:ℂ) (Complex.I*t)
  have hr := RCLike.re_le_norm (((2:ℂ)+Complex.I*t)-w)
  change (((2:ℂ)+Complex.I*t)-w).re ≤ ‖((2:ℂ)+Complex.I*t)-w‖ at hr
  have hd' : ‖((2:ℂ)+Complex.I*t)-w‖ ≤ 3/2 := by simpa only [norm_sub_rev] using hd
  have hn := norm_add_le (w-((2:ℂ)+Complex.I*t)) ((2:ℂ)+Complex.I*t)
  rw [sub_add_cancel] at hn
  have hn1 := norm_add_le (w-((2:ℂ)+Complex.I*t)) (((2:ℂ)+Complex.I*t)-1)
  rw [sub_add_sub_cancel] at hn1
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    zero_mul, mul_zero, sub_zero, add_zero] at hr
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Explicit upper bound on a radius-3/2 disk about 2+it, for every real height. -/
theorem zetaPoleRemoved_disk_upper (t : ℝ) {w : ℂ}
    (hw : w ∈ Metric.closedBall ((2:ℂ)+Complex.I*t) (3/2)) :
    ‖zetaPoleRemoved w‖ ≤ 1+3*(|t|+3)*(|t|+4) := by
  obtain ⟨hσ,hw0,hw1⟩ := disk_geometry t hw
  have hp : 0 < w.re := by linarith
  have hrat : (w.re+1)/w.re ≤ 3 := (div_le_iff₀ hp).mpr (by linarith)
  have hbound := zetaPoleRemoved_sub_one_bound hp
  have hprod : ‖w-1‖*‖w‖*((w.re+1)/w.re) ≤ (|t|+3)*(|t|+4)*3 := by
    gcongr
  have htri := norm_add_le (zetaPoleRemoved w-1) (1:ℂ)
  rw [sub_add_cancel, norm_one] at htri
  nlinarith

/-- A uniform nonzero center value for the same disks. -/
theorem zetaPoleRemoved_disk_center_lower (t : ℝ) :
    (1/2:ℝ) ≤ ‖zetaPoleRemoved ((2:ℂ)+Complex.I*t)‖ := by
  let c : ℂ := (2:ℂ)+Complex.I*t
  have hre : c.re = 2 := by simp [c]
  have hne : c ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hre] at this
  have hz := zeta_norm_lower (s := c) (by rw [hre]; norm_num)
  rw [hre] at hz
  norm_num at hz
  have hc : (1:ℝ) ≤ ‖c-1‖ := by
    have h := RCLike.re_le_norm (c-1)
    change (c-1).re ≤ ‖c-1‖ at h
    simpa only [Complex.sub_re, Complex.one_re, hre, sub_self, show (2:ℝ)-1 = 1 by norm_num] using h
  change (1/2:ℝ) ≤ ‖zetaPoleRemoved c‖
  rw [zetaPoleRemoved, Function.update_of_ne hne, norm_mul]
  have h := mul_le_mul hc hz (by norm_num : (0:ℝ) ≤ 1/2) (norm_nonneg (c-1))
  simpa using h

/-- A concrete nonvanishing margin around the removed pole. -/
theorem zetaPoleRemoved_near_one_lower {s : ℂ} (hs : ‖s-1‖ ≤ (1/4:ℝ)) :
    (13/48:ℝ) ≤ ‖zetaPoleRemoved s‖ := by
  have hr := RCLike.re_le_norm (1-s)
  change (1-s).re ≤ ‖1-s‖ at hr
  rw [norm_sub_rev] at hr
  simp only [Complex.sub_re, Complex.one_re] at hr
  have hσ : (3/4:ℝ) ≤ s.re := by linarith
  have hp : 0 < s.re := by linarith
  have hn := norm_add_le (s-1) (1:ℂ)
  rw [sub_add_cancel, norm_one] at hn
  have hn' : ‖s‖ ≤ (5/4:ℝ) := by linarith
  have hrat : (s.re+1)/s.re ≤ (7/3:ℝ) := (div_le_iff₀ hp).mpr (by linarith)
  have hprod : ‖s-1‖*‖s‖*((s.re+1)/s.re) ≤ (1/4:ℝ)*(5/4)*(7/3) := by
    gcongr
  have hb := zetaPoleRemoved_sub_one_bound hp
  have ht := norm_add_le (1-zetaPoleRemoved s) (zetaPoleRemoved s)
  rw [sub_add_cancel, norm_one, norm_sub_rev] at ht
  linarith

/-- Explicit zero-free disk crossing Re(s)=1; s=1 remains an excluded pole. -/
theorem zeta_ne_zero_near_one {s : ℂ} (hs : ‖s-1‖ ≤ (1/4:ℝ)) (hne : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro hz
  have h := zetaPoleRemoved_near_one_lower hs
  rw [zetaPoleRemoved, Function.update_of_ne hne, hz, mul_zero, norm_zero] at h
  norm_num at h

end
end JacobsthalFormal
