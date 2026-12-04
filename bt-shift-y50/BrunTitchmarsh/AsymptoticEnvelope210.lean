import BrunTitchmarsh.Selberg210Limits

/-! The exact Selberg envelope at y = 2*B*W^2, with an origin cost W.
Its effective denominator shift tends to the manuscript's exact parameter. -/
namespace BrunTitchmarsh
open Filter Topology

noncomputable def asymptoticLength210 (W : ℝ) : ℝ := 2 * selbergB210 * W^2

noncomputable def asymptoticEnvelope210 (W : ℝ) : ℝ :=
  asymptoticLength210 W / normalizedJ W +
    (106 / 35 : ℝ) * (normalizedUpsilon W / normalizedJ W)^2 + W

noncomputable def asymptoticCorrection210 (W : ℝ) : ℝ :=
  (106 / 35 : ℝ) / (2 * selbergB210) * (normalizedUpsilon W / W)^2 +
    (normalizedJ W)^2 / (2 * selbergB210 * W)

noncomputable def asymptoticEffectiveShift210 (W : ℝ) : ℝ :=
  2 * asymptoticLength210 W / asymptoticEnvelope210 W - Real.log (asymptoticLength210 W)

theorem asymptoticLength210_pos {W : ℝ} (hW : 0 < W) : 0 < asymptoticLength210 W := by
  have hb := selbergB210_bounds.1
  unfold asymptoticLength210
  positivity

theorem asymptoticCorrection210_nonneg {W : ℝ} (hW : 0 < W) :
    0 ≤ asymptoticCorrection210 W := by
  have hb := selbergB210_bounds.1
  unfold asymptoticCorrection210
  positivity

theorem asymptoticEnvelope210_pos {W : ℝ} (hW : 1 ≤ W) : 0 < asymptoticEnvelope210 W := by
  have hw : 0 < W := by linarith
  have hj := normalizedJ_pos hW
  have hy := asymptoticLength210_pos hw
  unfold asymptoticEnvelope210
  positivity

theorem asymptoticEnvelope210_factor {W : ℝ} (hW : 1 ≤ W) :
    asymptoticEnvelope210 W = asymptoticLength210 W *
      (normalizedJ W + asymptoticCorrection210 W) / (normalizedJ W)^2 := by
  have hw : W ≠ 0 := by linarith
  have hb := selbergB210_bounds.1.ne'
  have hj := (normalizedJ_pos hW).ne'
  unfold asymptoticEnvelope210 asymptoticCorrection210 asymptoticLength210
  field_simp
  ring

theorem primeCounting_asymptoticEnvelope210 {W x : ℝ} (hW : 7 ≤ W) :
    intervalPrimeCount x (asymptoticLength210 W) ≤ asymptoticEnvelope210 W := by
  have hw : 0 ≤ W := by linarith
  have hy := (asymptoticLength210_pos (by linarith : 0 < W)).le
  by_cases hx : W ≤ x
  · exact (primeCounting_selberg_real hW hx hy).trans (le_add_of_nonneg_right hw)
  · exact (intervalPrimeCount_le_shifted hw (le_of_not_ge hx) hy).trans
      (add_le_add_right (primeCounting_selberg_real hW le_rfl hy) W)

theorem asymptoticEffectiveShift210_identity {W : ℝ} (hW : 1 ≤ W) :
    asymptoticEffectiveShift210 W =
      2 * (normalizedJ W - Real.log W) - 2 * asymptoticCorrection210 W +
        2 * (asymptoticCorrection210 W)^2 / (normalizedJ W + asymptoticCorrection210 W) -
        Real.log (2 * selbergB210) := by
  have hw : 0 < W := by linarith
  have hb := selbergB210_bounds.1
  have hj := normalizedJ_pos hW
  have hq := asymptoticCorrection210_nonneg hw
  have hxq : normalizedJ W + asymptoticCorrection210 W ≠ 0 := by linarith
  have hy := asymptoticLength210_pos hw
  have hlog : Real.log (asymptoticLength210 W) = Real.log (2 * selbergB210) + 2 * Real.log W := by
    unfold asymptoticLength210
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hw.ne'), Real.log_pow]
    norm_num
  unfold asymptoticEffectiveShift210
  rw [hlog, asymptoticEnvelope210_factor hW]
  field_simp
  ring

theorem tendsto_asymptoticCorrection210 :
    Tendsto asymptoticCorrection210 atTop (𝓝 (1 / 2 : ℝ)) := by
  have hb := selbergB210_bounds.1.ne'
  have h := ((tendsto_normalizedUpsilon_div.pow 2).const_mul ((106 / 35 : ℝ) / (2 * selbergB210))).add
    (tendsto_normalizedJ_sq_div.div_const (2 * selbergB210))
  convert h using 1
  · funext W
    unfold asymptoticCorrection210
    ring
  · rw [zero_div, add_zero]
    unfold selbergB210
    have ha := upsilonDensity_210_ratio_bounds.1.ne'
    have had : upsilonDensity 210 ≠ 0 := by
      intro hz
      apply ha
      simp [hz]
    field_simp [had]
    ring

theorem tendsto_asymptoticEffectiveShift210 :
    Tendsto asymptoticEffectiveShift210 atTop (𝓝 selbergAsymptoticShift210) := by
  have hd := tendsto_normalizedJ_atTop.atTop_add tendsto_asymptoticCorrection210
  have hr := ((tendsto_asymptoticCorrection210.pow 2).const_mul 2).div_atTop hd
  have h := (((tendsto_normalizedJ_sub_log.const_mul 2).sub
    (tendsto_asymptoticCorrection210.const_mul 2)).add hr).sub_const (Real.log (2 * selbergB210))
  have he : 2 * selbergEta 210 - 2 * (1 / 2 : ℝ) + 0 - Real.log (2 * selbergB210) =
      selbergAsymptoticShift210 := by unfold selbergAsymptoticShift210; ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with W hW
  exact (asymptoticEffectiveShift210_identity hW).symm

end BrunTitchmarsh
