import BrunTitchmarsh.ProgressionLimits
import BrunTitchmarsh.ProgressionOriginBound

/-! The scaled progression envelope and its exact effective-shift limit. -/
namespace BrunTitchmarsh
open Filter Topology

noncomputable def progressionAsymptoticLength (k : ℕ) (W : ℝ) : ℝ := 2*progressionB k*W^2

noncomputable def progressionAsymptoticEnvelope (k : ℕ) (W : ℝ) : ℝ :=
  progressionAsymptoticLength k W/progressionNormalizedJ k W +
    wheelRhoReal (progressionWheel k)*(progressionNormalizedUpsilon k W/progressionNormalizedJ k W)^2 + W

noncomputable def progressionAsymptoticCorrection (k : ℕ) (W : ℝ) : ℝ :=
  wheelRhoReal (progressionWheel k)/(2*progressionB k)*(progressionNormalizedUpsilon k W/W)^2 +
    (progressionNormalizedJ k W)^2/(2*progressionB k*W)

noncomputable def progressionEffectiveShift (k : ℕ) (W : ℝ) : ℝ :=
  2*progressionAsymptoticLength k W/progressionAsymptoticEnvelope k W -
    Real.log (progressionAsymptoticLength k W)

theorem progressionAsymptoticLength_pos {k : ℕ} (hk : 0 < k) {W : ℝ} (hW : 0 < W) :
    0 < progressionAsymptoticLength k W := by
  have hb := progressionB_pos hk
  unfold progressionAsymptoticLength
  positivity

theorem progressionAsymptoticCorrection_nonneg {k : ℕ} (hk : 0 < k) {W : ℝ} (hW : 0 < W) :
    0 ≤ progressionAsymptoticCorrection k W := by
  have hb := progressionB_pos hk
  have hr := wheelRhoReal_pos (progressionWheel_pos k)
  unfold progressionAsymptoticCorrection
  positivity

theorem progressionAsymptoticEnvelope_pos {k : ℕ} (hk : 0 < k) {W : ℝ} (hW : 1 ≤ W) :
    0 < progressionAsymptoticEnvelope k W := by
  have hw : 0 < W := by linarith
  have hj := progressionNormalizedJ_pos hk hW
  have hy := progressionAsymptoticLength_pos hk hw
  have hr := wheelRhoReal_pos (progressionWheel_pos k)
  unfold progressionAsymptoticEnvelope
  positivity

theorem progressionAsymptoticEnvelope_factor {k : ℕ} (hk : 0 < k) {W : ℝ} (hW : 1 ≤ W) :
    progressionAsymptoticEnvelope k W = progressionAsymptoticLength k W *
      (progressionNormalizedJ k W+progressionAsymptoticCorrection k W)/(progressionNormalizedJ k W)^2 := by
  have hw : W ≠ 0 := by linarith
  have hb := (progressionB_pos hk).ne'
  have hj := (progressionNormalizedJ_pos hk hW).ne'
  unfold progressionAsymptoticEnvelope progressionAsymptoticCorrection progressionAsymptoticLength
  field_simp
  ring

theorem progressionPrimeCount_asymptoticEnvelope {k : ℕ} (hk : 0 < k) {W : ℝ}
    (hW : 7 ≤ W) (a : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    density k * progressionPrimeCount k a x ((k : ℝ)*progressionAsymptoticLength k W) ≤
      progressionAsymptoticEnvelope k W :=
  progressionPrimeCount_scaled_selberg hk hW a hx (progressionAsymptoticLength_pos hk (by linarith)).le

theorem progressionEffectiveShift_identity {k : ℕ} (hk : 0 < k) {W : ℝ} (hW : 1 ≤ W) :
    progressionEffectiveShift k W =
      2*(progressionNormalizedJ k W-Real.log W)-2*progressionAsymptoticCorrection k W +
        2*(progressionAsymptoticCorrection k W)^2/
          (progressionNormalizedJ k W+progressionAsymptoticCorrection k W) - Real.log (2*progressionB k) := by
  have hw : 0 < W := by linarith
  have hb := progressionB_pos hk
  have hj := progressionNormalizedJ_pos hk hW
  have hq := progressionAsymptoticCorrection_nonneg hk hw
  have hxq : progressionNormalizedJ k W+progressionAsymptoticCorrection k W ≠ 0 := by linarith
  have hy := progressionAsymptoticLength_pos hk hw
  have hlog : Real.log (progressionAsymptoticLength k W) = Real.log (2*progressionB k)+2*Real.log W := by
    unfold progressionAsymptoticLength
    rw [Real.log_mul (by positivity) (pow_ne_zero _ hw.ne'),Real.log_pow]
    norm_num
  unfold progressionEffectiveShift
  rw [hlog,progressionAsymptoticEnvelope_factor hk hW]
  field_simp
  ring

theorem tendsto_progressionAsymptoticCorrection {k : ℕ} (hk : 0 < k) :
    Tendsto (progressionAsymptoticCorrection k) atTop (𝓝 (1/2 : ℝ)) := by
  have hb := (progressionB_pos hk).ne'
  have h := (((tendsto_progressionNormalizedUpsilon_div hk).pow 2).const_mul
    (wheelRhoReal (progressionWheel k)/(2*progressionB k))).add
      ((tendsto_progressionNormalizedJ_sq_div hk).div_const (2*progressionB k))
  convert h using 1
  · funext W
    unfold progressionAsymptoticCorrection
    ring
  · rw [zero_div,add_zero]
    have ha := (normalizedUpsilonDensity_pos (progressionModulus_pos hk)).ne'
    have hr := (wheelRhoReal_pos (progressionWheel_pos k)).ne'
    unfold progressionB
    field_simp

theorem tendsto_progressionEffectiveShift {k : ℕ} (hk : 0 < k) :
    Tendsto (progressionEffectiveShift k) atTop (𝓝 (progressionAsymptoticShift k)) := by
  have hd := (tendsto_progressionNormalizedJ_atTop hk).atTop_add
    (tendsto_progressionAsymptoticCorrection hk)
  have hr := (((tendsto_progressionAsymptoticCorrection hk).pow 2).const_mul 2).div_atTop hd
  have h := ((((tendsto_progressionNormalizedJ_sub_log hk).const_mul 2).sub
    ((tendsto_progressionAsymptoticCorrection hk).const_mul 2)).add hr).sub_const
      (Real.log (2*progressionB k))
  have he : 2*selbergEta (progressionModulus k)-2*(1/2 : ℝ)+0-Real.log (2*progressionB k) =
      progressionAsymptoticShift k := by unfold progressionAsymptoticShift; ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with W hW
  exact (progressionEffectiveShift_identity hk hW).symm

end BrunTitchmarsh
