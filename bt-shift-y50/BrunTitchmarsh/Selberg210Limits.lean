import BrunTitchmarsh.OriginTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Limits for the actual sieve sums, including the vanishing origin cost. -/
namespace BrunTitchmarsh
open Filter Topology

theorem tendsto_normalizedJ_sub_log :
    Tendsto (fun W : ℝ => normalizedJ W - Real.log W) atTop (𝓝 (selbergEta 210)) := by
  have h := (tendsto_jSum_sub_log_eta (M := 210) (by norm_num)).const_mul (35 / 8 : ℝ)
  simp only [density_210] at h
  convert h using 1
  · funext W
    unfold normalizedJ
    ring
  · ring

theorem tendsto_normalizedJ_atTop : Tendsto normalizedJ atTop atTop := by
  have h := Real.tendsto_log_atTop.atTop_add tendsto_normalizedJ_sub_log
  convert h using 1
  funext W
  ring

theorem tendsto_inv_sqrt_atTop :
    Tendsto (fun W : ℝ => 1 / Real.sqrt W) atTop (𝓝 0) := by
  have hi : Tendsto (fun W : ℝ => 1 / W) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  simpa only [Real.sqrt_inv, Real.sqrt_zero, Real.sqrt_one, one_div] using hi.sqrt

theorem tendsto_ratio_of_sqrt_error {f : ℝ → ℝ} {A K : ℝ}
    (he : ∀ W : ℝ, 1 ≤ W → |f W - A * W| ≤ K * Real.sqrt W) :
    Tendsto (fun W => f W / W) atTop (𝓝 A) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb : Tendsto (fun W : ℝ => K / Real.sqrt W) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using tendsto_inv_sqrt_atTop.const_mul K
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hb
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with W hW
  have hw : 0 < W := by linarith
  have hs : 0 < Real.sqrt W := Real.sqrt_pos.mpr hw
  rw [Real.norm_eq_abs]
  calc
    |f W / W - A| = |f W - A * W| / W := by
      calc
        _ = |(f W - A * W) / W| := by congr 1 <;> field_simp <;> ring
        _ = _ := by rw [abs_div, abs_of_pos hw]
    _ ≤ (K * Real.sqrt W) / W := div_le_div_of_nonneg_right (he W hW) hw.le
    _ = K / Real.sqrt W := by
      apply (div_eq_div_iff hw.ne' hs.ne').mpr
      rw [mul_assoc, ← pow_two, Real.sq_sqrt hw.le]

theorem tendsto_upsilonSum_210_div :
    Tendsto (fun W : ℝ => upsilonSum 210 W / W) atTop (𝓝 (upsilonDensity 210)) :=
  tendsto_ratio_of_sqrt_error (fun _ hW => upsilonSum_210_error_certified (by linarith))

theorem tendsto_normalizedUpsilon_div :
    Tendsto (fun W : ℝ => normalizedUpsilon W / W) atTop
      (𝓝 (upsilonDensity 210 / (8 / 35 : ℝ))) := by
  have h := tendsto_upsilonSum_210_div.const_mul (35 / 8 : ℝ)
  convert h using 1
  · funext W
    unfold normalizedUpsilon
    ring
  · ring

/-- Even the coarse origin cost W is negligible at second logarithmic order. -/
theorem tendsto_normalizedJ_sq_div :
    Tendsto (fun W : ℝ => (normalizedJ W)^2 / W) atTop (𝓝 0) := by
  have h1 : Tendsto (fun W : ℝ => Real.log W / W) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun W : ℝ => (Real.log W)^2 / W) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hi : Tendsto (fun W : ℝ => 1 / W) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have h := (h2.add ((tendsto_normalizedJ_sub_log.mul h1).const_mul 2)).add
    ((tendsto_normalizedJ_sub_log.pow 2).mul hi)
  convert h using 1
  · funext W
    ring
  · ring

end BrunTitchmarsh
