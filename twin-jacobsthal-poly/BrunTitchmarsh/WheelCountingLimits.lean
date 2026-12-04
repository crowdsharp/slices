import BrunTitchmarsh.WheelCountingSieve
import BrunTitchmarsh.ProgressionLimits
import BrunTitchmarsh.Selberg210Limits
import BrunTitchmarsh.UniversalWheelEnvelope

/-! Normalized analytic limits for each fixed positive wheel. -/
namespace BrunTitchmarsh
open Filter Topology

theorem tendsto_wheelNormalizedJ_sub_log {k : ℕ} (hk : 0 < k) :
    Tendsto (fun W : ℝ => wheelNormalizedJ k W - Real.log W) atTop
      (𝓝 (selbergEta k)) := by
  have hd := (density_pos hk).ne'
  have h := (tendsto_jSum_sub_log_eta hk).div_const
    (density k)
  convert h using 1
  · funext W
    unfold wheelNormalizedJ
    field_simp
  · field_simp

theorem tendsto_wheelNormalizedJ_atTop {k : ℕ} (hk : 0 < k) :
    Tendsto (wheelNormalizedJ k) atTop atTop := by
  have h := Real.tendsto_log_atTop.atTop_add (tendsto_wheelNormalizedJ_sub_log hk)
  convert h using 1
  funext W
  ring

theorem tendsto_wheelNormalizedUpsilon_div {k : ℕ} (hk : 0 < k) :
    Tendsto (fun W : ℝ => wheelNormalizedUpsilon k W/W) atTop
      (𝓝 (normalizedUpsilonDensity k)) := by
  have h := (tendsto_upsilonSum_div_unconditional hk).div_const
    (density k)
  convert h using 1
  funext W
  unfold wheelNormalizedUpsilon
  ring

theorem tendsto_wheelNormalizedJ_sq_div {k : ℕ} (hk : 0 < k) :
    Tendsto (fun W : ℝ => (wheelNormalizedJ k W)^2/W) atTop (𝓝 0) := by
  have h1 : Tendsto (fun W : ℝ => Real.log W/W) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun W : ℝ => (Real.log W)^2/W) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hi : Tendsto (fun W : ℝ => 1/W) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have h := (h2.add (((tendsto_wheelNormalizedJ_sub_log hk).mul h1).const_mul 2)).add
    (((tendsto_wheelNormalizedJ_sub_log hk).pow 2).mul hi)
  convert h using 1
  · funext W
    ring
  · simp

end BrunTitchmarsh
