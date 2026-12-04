import Pass65CertifiedBands

namespace TwinBrunSieve.Certificate66
open Set
open Certificate59 Certificate61 Certificate65

theorem triangle_budget_large {l : ℝ} (hl : 3.3 ≤ l) :
    1-Real.sin (2*Real.pi*l)/(2*Real.pi*l) ≤ 1.051 := by
  have hk : 19.8 ≤ 2*Real.pi*l := by
    nlinarith [Real.pi_gt_three,mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (sub_nonneg.mpr hl)]
  have h : -(0.051 : ℝ) ≤ Real.sin (2*Real.pi*l)/(2*Real.pi*l) := by
    apply (le_div_iff₀ (by linarith)).mpr
    linarith [Real.neg_one_le_sin (2*Real.pi*l)]
  linarith

theorem triangle_budget_rising {l : ℝ} (n : ℕ) (hl : (n:ℝ) ≤ l) (hu : l ≤ (n:ℝ)+1/2) :
    1-Real.sin (2*Real.pi*l)/(2*Real.pi*l) ≤ 1 := by
  have h : 0 ≤ Real.sin (2*Real.pi*(l-n)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr hl)
    · nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hu)]
  have he : 2*Real.pi*l = 2*Real.pi*(l-n)+(2*n : ℕ)*Real.pi := by push_cast; ring
  rw [he,Real.sin_add_nat_mul_pi]
  rw [pow_mul]
  norm_num
  have hp : 0 ≤ l := (Nat.cast_nonneg n).trans hl
  have hd : 0 ≤ 2*Real.pi*(l-n)+(2*n : ℕ)*Real.pi := by rw [← he]; positivity
  push_cast at hd
  exact div_nonneg h hd

theorem half_phase_linear (l : ℝ) (n : ℕ) :
    |Real.cos (Real.pi*l)| ≤ 3.15*|l-(n+1/2)| :=
  (half_integer_phase l n).trans (mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (abs_nonneg _))

private theorem quarter_cosine {t : ℝ} (h0 : 0 ≤ t) (hu : t ≤ 1/4) :
    |Real.cos (Real.pi*t)| ≤ 1-4.67*t^2 := by
  have hx : 0 ≤ Real.pi*t := by positivity
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi*t)
    (show Real.pi*t ≤ Real.pi/2 by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hu),Real.pi_pos])
  rw [abs_of_nonneg hc]
  have hlo : 9.865 ≤ Real.pi^2 := by nlinarith [Real.pi_gt_d4]
  have hp4 : Real.pi^4 ≤ 100 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr pi_sq_lt_ten.le) (show 0 ≤ 10+Real.pi^2 by positivity)]
  have ht2 : t^2 ≤ (1/4 : ℝ)^2 := by gcongr
  nlinarith only [cosine_le_quartic hx,mul_le_mul_of_nonneg_right hp4 (pow_nonneg h0 4),
    mul_le_mul_of_nonneg_right hlo (sq_nonneg t),mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)]

theorem phase_before_four {l : ℝ} (hl : 3.75 ≤ l) (hu : l ≤ 4) :
    |Real.cos (Real.pi*l)| ≤ 1-4.67*(4-l)^2 := by
  have h := quarter_cosine (t := 4-l) (by linarith) (by linarith)
  rw [show Real.pi*l = (4 : ℕ)*Real.pi-Real.pi*(4-l) by push_cast; ring,Real.cos_nat_mul_pi_sub]
  norm_num at *; exact h

theorem triangle_before_four {l : ℝ} (hl : 3.75 ≤ l) (hu : l ≤ 4) :
    1-Real.sin (2*Real.pi*l)/(2*Real.pi*l) ≤ 1+(4-l)/3.75 := by
  have ht : 0 ≤ 2*Real.pi*(4-l) := mul_nonneg (by positivity) (sub_nonneg.mpr hu)
  have hs := Real.abs_sin_le_abs (x := 2*Real.pi*(4-l))
  rw [abs_of_nonneg ht] at hs
  have he : Real.sin (2*Real.pi*l) = -Real.sin (2*Real.pi*(4-l)) := by
    rw [show 2*Real.pi*l = (8 : ℕ)*Real.pi-2*Real.pi*(4-l) by push_cast; ring,Real.sin_nat_mul_pi_sub]
    norm_num
  have hdiv : -(4-l)/l ≤ Real.sin (2*Real.pi*l)/(2*Real.pi*l) := by
    apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right (abs_le.mp hs).2 (show 0 ≤ l by linarith)]
  have hb : (4-l)/l ≤ (4-l)/3.75 := by gcongr; linarith
  rw [neg_div] at hdiv
  linarith

end TwinBrunSieve.Certificate66
