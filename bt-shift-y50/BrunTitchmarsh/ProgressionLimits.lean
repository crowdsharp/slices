import BrunTitchmarsh.ProgressionAsymptoticParameters
import BrunTitchmarsh.Selberg210Limits
import BrunTitchmarsh.UniversalWheelEnvelope

/-! Normalized analytic limits for each fixed positive progression modulus. -/
namespace BrunTitchmarsh
open Filter Topology

theorem tendsto_progressionNormalizedJ_sub_log {k : ℕ} (hk : 0 < k) :
    Tendsto (fun W : ℝ => progressionNormalizedJ k W - Real.log W) atTop
      (𝓝 (selbergEta (progressionModulus k))) := by
  have hd := (density_pos (progressionModulus_pos hk)).ne'
  have h := (tendsto_jSum_sub_log_eta (progressionModulus_pos hk)).div_const
    (density (progressionModulus k))
  convert h using 1
  · funext W
    unfold progressionNormalizedJ
    field_simp
  · field_simp

theorem tendsto_progressionNormalizedJ_atTop {k : ℕ} (hk : 0 < k) :
    Tendsto (progressionNormalizedJ k) atTop atTop := by
  have h := Real.tendsto_log_atTop.atTop_add (tendsto_progressionNormalizedJ_sub_log hk)
  convert h using 1
  funext W
  ring

theorem tendsto_upsilonSum_div_unconditional {M : ℕ} (hM : 0 < M) :
    Tendsto (fun W : ℝ => upsilonSum M W/W) atTop (𝓝 (upsilonDensity M)) := by
  apply tendsto_ratio_of_sqrt_error (K :=
    max ((M.totient : ℝ)+2*density M) (squarefreeDensity M)*convolutionHalfMass M)
  intro W hW
  have h := upsilonSum_error_unconditional hM (by linarith : 0 ≤ W)
  convert h using 1
  ring

theorem tendsto_progressionNormalizedUpsilon_div {k : ℕ} (hk : 0 < k) :
    Tendsto (fun W : ℝ => progressionNormalizedUpsilon k W/W) atTop
      (𝓝 (normalizedUpsilonDensity (progressionModulus k))) := by
  have h := (tendsto_upsilonSum_div_unconditional (progressionModulus_pos hk)).div_const
    (density (progressionModulus k))
  convert h using 1
  · funext W
    unfold progressionNormalizedUpsilon
    ring
  · rfl

theorem tendsto_progressionNormalizedJ_sq_div {k : ℕ} (hk : 0 < k) :
    Tendsto (fun W : ℝ => (progressionNormalizedJ k W)^2/W) atTop (𝓝 0) := by
  have h1 : Tendsto (fun W : ℝ => Real.log W/W) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun W : ℝ => (Real.log W)^2/W) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hi : Tendsto (fun W : ℝ => 1/W) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have h := (h2.add (((tendsto_progressionNormalizedJ_sub_log hk).mul h1).const_mul 2)).add
    (((tendsto_progressionNormalizedJ_sub_log hk).pow 2).mul hi)
  convert h using 1
  · funext W
    ring
  · simp

end BrunTitchmarsh
