import Subcubic.SelbergPsiMultiplicative

/-! The two elementary telescoping inequalities used for the Euler tails. -/
namespace Subcubic

theorem euler_reciprocal_step {t : ℝ} (ht : 1 < t) :
    2/(t*(t+1)) < 1/(t-1)-1/(t+1) := by
  have ht0 : 0 < t := by linarith
  have hm : 0 < t-1 := by linarith
  have hp : 0 < t+1 := by linarith
  have he : 1/(t-1)-1/(t+1) = 2/((t-1)*(t+1)) := by
    field_simp [hm.ne', hp.ne']
    <;> ring
  rw [he]
  apply (div_lt_div_iff₀ (mul_pos ht0 hp) (mul_pos hm hp)).mpr
  nlinarith

theorem euler_sqrt_step {t : ℝ} (ht : 1 < t) :
    2/(t*Real.sqrt (t+1)) <
      2*(1/Real.sqrt (t-1)-1/Real.sqrt (t+1)) := by
  have ht0 : 0 < t := by linarith
  have hm : 0 < t-1 := by linarith
  have hp : 0 < t+1 := by linarith
  have hu := Real.sqrt_pos.mpr hm
  have hv := Real.sqrt_pos.mpr hp
  have hsq : ((t+1)*Real.sqrt (t-1))^2 < (t*Real.sqrt (t+1))^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt hp.le]
    nlinarith
  have hstep : (t+1)*Real.sqrt (t-1) < t*Real.sqrt (t+1) :=
    (sq_lt_sq₀ (mul_nonneg hp.le hu.le) (mul_nonneg ht0.le hv.le)).mp hsq
  have he : 2*(1/Real.sqrt (t-1)-1/Real.sqrt (t+1)) =
      (2*(Real.sqrt (t+1)-Real.sqrt (t-1)))/(Real.sqrt (t-1)*Real.sqrt (t+1)) := by
    field_simp [hu.ne', hv.ne']
    <;> ring
  rw [he]
  apply (div_lt_div_iff₀ (mul_pos ht0 hv) (mul_pos hu hv)).mpr
  have hh := mul_lt_mul_of_pos_right hstep hv
  nlinarith only [hh]

noncomputable def eulerTailOneTerm (k : ℕ) : ℝ :=
  2/((2*(k:ℝ))*(2*k+1))

noncomputable def eulerTailSqrtTerm (k : ℕ) : ℝ :=
  2/((2*(k:ℝ))*Real.sqrt (2*k+1))

theorem eulerTailOneTerm_step {k : ℕ} (hk : 1 ≤ k) :
    eulerTailOneTerm k < 1/(2*(k:ℝ)-1)-1/(2*(k+1:ℕ)-1:ℝ) := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h := euler_reciprocal_step (by linarith : 1 < 2*(k:ℝ))
  unfold eulerTailOneTerm
  convert h using 1 <;> push_cast <;> ring

theorem eulerTailSqrtTerm_step {k : ℕ} (hk : 1 ≤ k) :
    eulerTailSqrtTerm k <
      2/Real.sqrt (2*(k:ℝ)-1)-2/Real.sqrt (2*(k+1:ℕ)-1:ℝ) := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h := euler_sqrt_step (by linarith : 1 < 2*(k:ℝ))
  unfold eulerTailSqrtTerm
  convert h using 1 <;> push_cast <;> ring

end Subcubic
