import JacobsthalFormal.ZetaContourBoundV224
import JacobsthalFormal.PerronKernelBoundsV224

/-! A finite-height rectangle lying in the proved quarter-width zero-free strip. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set
noncomputable section

theorem zetaLocalErrorBudget_mono_abs {u t : ℝ} (hut : |u| ≤ |t|) :
    zetaLocalErrorBudget u ≤ zetaLocalErrorBudget t := by
  have hp : (|u|+3)*(|u|+4) ≤ (|t|+3)*(|t|+4) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hl := Real.log_le_log (by positivity :
      (0:ℝ) < 2*(1+3*(|u|+3)*(|u|+4)))
    (show 2*(1+3*(|u|+3)*(|u|+4)) ≤ 2*(1+3*(|t|+3)*(|t|+4)) by nlinarith)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl
    zetaLocalRemainderCoefficient_pos.le)

theorem zetaZeroFreeWidth_antitone_abs {u t : ℝ} (hut : |u| ≤ |t|) :
    zetaZeroFreeWidth t ≤ zetaZeroFreeWidth u := by
  unfold zetaZeroFreeWidth
  exact div_le_div_of_nonneg_left (by norm_num)
    (by have := zetaLocalErrorBudget_ge_one u; linarith)
    (mul_le_mul_of_nonneg_left (zetaLocalErrorBudget_mono_abs hut) (by norm_num))

def zetaContourLeft (T : ℝ) : ℝ := 1-zetaZeroFreeWidth T/4

theorem zetaContourLeft_pos (T : ℝ) : 0 < zetaContourLeft T := by
  have := zetaZeroFreeWidth_le T
  unfold zetaContourLeft
  linarith

theorem zetaContourLeft_lt_one (T : ℝ) : zetaContourLeft T < 1 := by
  have := zetaZeroFreeWidth_pos T
  unfold zetaContourLeft
  linarith

def zetaContourRectangle (σ T : ℝ) : Set ℂ :=
  Icc (zetaContourLeft T) σ ×ℂ Icc (-T) T

theorem zetaContourRectangle_mem_quarter_strip {σ T : ℝ} {s : ℂ}
    (hs : s ∈ zetaContourRectangle σ T) :
    1-zetaZeroFreeWidth s.im/4 ≤ s.re := by
  have ht : |s.im| ≤ |T| := (abs_le.mpr hs.2).trans (le_abs_self T)
  have hw := zetaZeroFreeWidth_antitone_abs ht
  have hr := hs.1.1
  change 1-zetaZeroFreeWidth T/4 ≤ s.re at hr
  linarith

theorem zetaContourRectangle_re_pos {σ T : ℝ} {s : ℂ}
    (hs : s ∈ zetaContourRectangle σ T) : 0 < s.re :=
  (zetaContourLeft_pos T).trans_le hs.1.1

theorem zetaPoleRemoved_ne_zero_on_contour_rectangle {σ T : ℝ} {s : ℂ}
    (hs : s ∈ zetaContourRectangle σ T) : zetaPoleRemoved s ≠ 0 := by
  apply zetaPoleRemoved_ne_zero_explicit_strip
  have h := zetaContourRectangle_mem_quarter_strip hs
  have hw := zetaZeroFreeWidth_pos s.im
  linarith

end
end JacobsthalFormal
