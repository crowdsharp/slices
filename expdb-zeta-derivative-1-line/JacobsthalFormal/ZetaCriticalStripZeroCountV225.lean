import JacobsthalFormal.ZetaSecondOrderContinuationV225
import JacobsthalFormal.ZetaLocalZeroCountV224

/-! Theorem 1.3(2): Contour-free local zero-multiplicity bound across unit-height
slices [0,1] x [t-1, t+1] of the full critical strip using the second-order
Euler--Maclaurin bound on D(2+it, 5/2) and Blaschke reflection. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators
noncomputable section

def zetaStripOuterBound2 (t : ℝ) : ℝ :=
  (|t|+11/2)/2 + ((|t|+7/2)*(|t|+9/2)*(|t|+11/2))/4

theorem zetaStripOuterBound2_pos (t : ℝ) : 0 < zetaStripOuterBound2 t := by
  unfold zetaStripOuterBound2
  have := abs_nonneg t
  positivity

private theorem strip_disk_geometry (t : ℝ) {w : ℂ}
    (hw : w ∈ closedBall ((2:ℂ)+Complex.I*t) (5/2)) :
    -(1/2:ℝ) ≤ w.re ∧ ‖w-1‖ ≤ |t|+7/2 ∧ ‖w‖ ≤ |t|+9/2 ∧ ‖w+1‖ ≤ |t|+11/2 := by
  have hd : ‖w-((2:ℂ)+Complex.I*t)‖ ≤ 5/2 := mem_closedBall_iff_norm.mp hw
  have hd' : ‖((2:ℂ)+Complex.I*t)-w‖ ≤ 5/2 := by simpa only [norm_sub_rev] using hd
  have hr := RCLike.re_le_norm (((2:ℂ)+Complex.I*t)-w)
  change (((2:ℂ)+Complex.I*t)-w).re ≤ ‖((2:ℂ)+Complex.I*t)-w‖ at hr
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    zero_mul, mul_zero, sub_zero, add_zero] at hr
  have hc0 : ‖(2:ℂ)+Complex.I*t‖ ≤ 2+|t| := by
    simpa using norm_add_le (2:ℂ) (Complex.I*t)
  have hc_m1 : ‖((2:ℂ)+Complex.I*t)-1‖ ≤ 1+|t| := by
    rw [show ((2:ℂ)+Complex.I*t)-1 = (1:ℂ)+Complex.I*t by ring]
    simpa using norm_add_le (1:ℂ) (Complex.I*t)
  have hc_p1 : ‖((2:ℂ)+Complex.I*t)+1‖ ≤ 3+|t| := by
    rw [show ((2:ℂ)+Complex.I*t)+1 = (3:ℂ)+Complex.I*t by ring]
    have h := norm_add_le (3:ℂ) (Complex.I*t)
    norm_num at h
    simpa using h
  have hn0 := norm_add_le (w-((2:ℂ)+Complex.I*t)) ((2:ℂ)+Complex.I*t)
  rw [sub_add_cancel] at hn0
  have hnm1 := norm_add_le (w-((2:ℂ)+Complex.I*t)) (((2:ℂ)+Complex.I*t)-1)
  rw [sub_add_sub_cancel] at hnm1
  have hnp1 := norm_add_le (w-((2:ℂ)+Complex.I*t)) (((2:ℂ)+Complex.I*t)+1)
  rw [show w-((2:ℂ)+Complex.I*t)+(((2:ℂ)+Complex.I*t)+1) = w+1 by ring] at hnp1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit upper bound on G(s) across the radius-5/2 disk reaching Re(w) = -1/2. -/
theorem zetaPoleRemoved_strip_disk_upper (t : ℝ) {w : ℂ}
    (hw : w ∈ closedBall ((2:ℂ)+Complex.I*t) (5/2)) :
    ‖zetaPoleRemoved w‖ ≤ zetaStripOuterBound2 t := by
  obtain ⟨hσ, hw_m1, hw0, hw_p1⟩ := strip_disk_geometry t hw
  have hs : -1 < w.re := by linarith
  have herr := zetaPoleRemoved_approx2_error (N := 1) (by norm_num) hs
  have happ : zetaEulerApprox2 1 w = (w+1)/2 + zetaEulerCell2 0 w := by
    simp [zetaEulerApprox2]
  have h1rpow : ∀ r : ℝ, (1:ℝ)^r = 1 := fun r => by
    rw [Real.rpow_def_of_pos zero_lt_one, Real.log_one, zero_mul, Real.exp_zero]
  have hcell0 := zetaEulerCell2_norm_bound hs 0
  simp only [Nat.cast_zero, zero_add, h1rpow, mul_one] at hcell0
  simp only [Nat.cast_one, h1rpow, mul_one] at herr
  have hden : 12*(1/2:ℝ) ≤ 12*(w.re+1) := by linarith
  have herr' : ‖zetaPoleRemoved w - zetaEulerApprox2 1 w‖ ≤
      (1/6:ℝ)*‖w-1‖*‖w‖*‖w+1‖ := by
    calc
      _ ≤ ‖w-1‖*‖w‖*‖w+1‖ / (12*(w.re+1)) := herr
      _ ≤ ‖w-1‖*‖w‖*‖w+1‖ / (12*(1/2:ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = (1/6:ℝ)*‖w-1‖*‖w‖*‖w+1‖ := by ring
  have htri1 := norm_add_le (zetaPoleRemoved w - zetaEulerApprox2 1 w) (zetaEulerApprox2 1 w)
  rw [sub_add_cancel] at htri1
  have h2norm : ‖(2:ℂ)‖ = 2 := by norm_num
  have htri2 : ‖zetaEulerApprox2 1 w‖ ≤ ‖w+1‖/2 + ‖zetaEulerCell2 0 w‖ := by
    rw [happ]
    exact (norm_add_le ((w+1)/2) (zetaEulerCell2 0 w)).trans_eq (by rw [norm_div, h2norm])
  have hprod : ‖w-1‖*‖w‖*‖w+1‖ ≤ (|t|+7/2)*(|t|+9/2)*(|t|+11/2) := by
    have h12 := mul_le_mul hw_m1 hw0 (norm_nonneg _) (by positivity)
    exact mul_le_mul h12 hw_p1 (norm_nonneg _) (by positivity)
  unfold zetaStripOuterBound2
  linarith

/-- Every point in the full-width critical-strip window [0,1] x [t-1, t+1]
lies strictly inside the closed disk D(2+it, 9/4). -/
theorem criticalStripSlice_subset_disk (t : ℝ) {z : ℂ}
    (hre0 : 0 ≤ z.re) (hre1 : z.re ≤ 1) (him : |z.im - t| ≤ 1) :
    z ∈ closedBall ((2:ℂ)+Complex.I*t) (9/4) := by
  rw [mem_closedBall_iff_norm]
  have hsq : ‖z - ((2:ℂ)+Complex.I*t)‖^2 = (z.re - 2)^2 + (z.im - t)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im,
      zero_mul, mul_zero, sub_zero, add_zero, one_mul]
    ring
  have hre_sq : (z.re - 2)^2 ≤ 4 := by nlinarith
  have him_sq : (z.im - t)^2 ≤ 1 := by
    have h := abs_le.mp him
    nlinarith
  have htot : ‖z - ((2:ℂ)+Complex.I*t)‖^2 ≤ (9/4:ℝ)^2 := by nlinarith
  nlinarith [norm_nonneg (z - ((2:ℂ)+Complex.I*t))]

def zetaCriticalStripZeros (t : ℝ) : Finset ℂ :=
  (zetaDiskZeros ((2:ℂ)+Complex.I*t) (9/4)).filter
    (fun z => 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - t| ≤ 1)

def zetaCriticalStripZeroCount (t : ℝ) : ℕ :=
  ∑ a ∈ zetaCriticalStripZeros t, zetaZeroMultiplicity a

theorem mem_zetaCriticalStripZeros (t : ℝ) (a : ℂ) :
    a ∈ zetaCriticalStripZeros t ↔
      (0 ≤ a.re ∧ a.re ≤ 1 ∧ |a.im - t| ≤ 1) ∧ a ≠ 1 ∧ riemannZeta a = 0 := by
  simp only [zetaCriticalStripZeros, Finset.mem_filter, mem_zetaDiskZeros]
  constructor
  · rintro ⟨⟨_, hne, hz⟩, hslice⟩
    exact ⟨hslice, hne, hz⟩
  · rintro ⟨⟨h0, h1, him⟩, hne, hz⟩
    exact ⟨⟨criticalStripSlice_subset_disk t h0 h1 him, hne, hz⟩, ⟨h0, h1, him⟩⟩

theorem zetaCriticalStripZeroCount_le_disk (t : ℝ) :
    zetaCriticalStripZeroCount t ≤ zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (9/4) := by
  unfold zetaCriticalStripZeroCount zetaDiskZeroCount zetaCriticalStripZeros
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem zetaDiskZeroCount_nine_fourths_power (t : ℝ) :
    (10/9:ℝ)^zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (9/4) ≤
      2 * zetaStripOuterBound2 t := by
  have h := entire_disk_zero_count_power zetaPoleRemoved_differentiable
    (zetaDiskZeros ((2:ℂ)+Complex.I*t) (9/4)) ((2:ℂ)+Complex.I*t)
    (r := 9/4) (R := 5/2) (L := 1/2) (M := zetaStripOuterBound2 t)
    (by norm_num) (by norm_num) (by norm_num) (zetaPoleRemoved_disk_center_lower t)
    (fun a ha => ((mem_zetaDiskZeros _ a _).mp ha).1)
    (fun z hz => zetaPoleRemoved_strip_disk_upper t (sphere_subset_closedBall hz))
  change ((5/2:ℝ)/(9/4))^zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (9/4) ≤
    zetaStripOuterBound2 t / (1/2) at h
  norm_num at h
  convert h using 1 <;> ring

theorem zetaDiskZeroCount_nine_fourths_le (t : ℝ) :
    (zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (9/4) : ℝ) ≤
      Real.log (2 * zetaStripOuterBound2 t) / Real.log (10/9) := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 10/9))).mpr
  have h := Real.log_le_log (pow_pos (by norm_num : (0:ℝ) < 10/9) _)
    (zetaDiskZeroCount_nine_fourths_power t)
  simpa only [Real.log_pow] using h

/-- Theorem 1.3(2): Unconditional contour-free zero-multiplicity bound across
the full-width critical-strip slice [0,1] x [t-1, t+1]. -/
theorem zetaCriticalStripZeroCount_le (t : ℝ) :
    (zetaCriticalStripZeroCount t : ℝ) ≤
      Real.log (2 * zetaStripOuterBound2 t) / Real.log (10/9) := by
  have h : (zetaCriticalStripZeroCount t : ℝ) ≤
      (zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (9/4) : ℝ) := by
    exact_mod_cast zetaCriticalStripZeroCount_le_disk t
  exact h.trans (zetaDiskZeroCount_nine_fourths_le t)

end
end JacobsthalFormal
