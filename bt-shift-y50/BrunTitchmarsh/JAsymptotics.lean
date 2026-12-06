import BrunTitchmarsh.JLogEnvelope
import BrunTitchmarsh.UniversalWheelEnvelope
import Mathlib.Analysis.SpecificLimits.Basic

/-! Existence and uniqueness of the logarithmic constant for every positive wheel.
No prime-log evaluation of that constant is assumed. -/
namespace BrunTitchmarsh
open Filter Topology

noncomputable def jCountErrorConstant (M : ℕ) : ℝ :=
  max ((M.totient : ℝ) + 2 * density M) (squarefreeDensity M) * convolutionHalfMass M

theorem jCountErrorConstant_nonneg (M : ℕ) : 0 ≤ jCountErrorConstant M := by
  apply mul_nonneg ((squarefreeDensity_nonneg M).trans (le_max_right _ _))
  unfold convolutionHalfMass
  exact tsum_nonneg (fun _ => by positivity)

theorem jCount_error_unconditional {M : ℕ} (hM : 0 < M) {X : ℝ} (hX : 0 ≤ X) :
    |jCount M X - density M * X| ≤ jCountErrorConstant M * Real.sqrt X := by
  have h := jCount_error_density (Nat.ne_of_gt hM)
    (fun _ hx => squarefreeCount_error_unconditional hM hx) hX
  calc
    _ ≤ _ := h
    _ = _ := by unfold jCountErrorConstant; ring

theorem jResidual_bound_unconditional {M : ℕ} (hM : 0 < M) (n : ℕ) :
    |jResidual M n| ≤ jCountErrorConstant M * Real.sqrt n :=
  jCount_error_unconditional hM (Nat.cast_nonneg n)

theorem jConstant_summable {M : ℕ} (hM : 0 < M) :
    Summable (fun k : ℕ => jResidual M (k + 1) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ))) :=
  jResidual_series_summable (fun n _ => jResidual_bound_unconditional hM n)

theorem jSum_log_error_unconditional {M : ℕ} (hM : 0 < M) {X : ℝ} (hX : 1 ≤ X) :
    |jSum M X - density M * Real.log X - jLogConstant M| ≤
      3 * jCountErrorConstant M / Real.sqrt ⌊X⌋₊ + density M / (⌊X⌋₊ : ℝ) :=
  jSum_log_error_floor (jCountErrorConstant_nonneg M)
    (fun n _ => jResidual_bound_unconditional hM n) hX

theorem tendsto_jSum_sub_log_of_count_error {M : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n) :
    Tendsto (fun X : ℝ => jSum M X - density M * Real.log X)
      atTop (𝓝 (jLogConstant M)) := by
  have hi : Tendsto (fun X : ℝ => 1 / (⌊X⌋₊ : ℝ)) atTop (𝓝 0) := by
    have hfloor : Tendsto (fun X : ℝ => (⌊X⌋₊ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop (α := ℝ))
    rw [show (fun X : ℝ => 1 / (⌊X⌋₊ : ℝ)) =
        (fun r : ℝ => r⁻¹) ∘ (fun X : ℝ => (⌊X⌋₊ : ℝ)) by ext X; simp [one_div]]
    exact tendsto_inv_atTop_zero.comp hfloor
  have hs : Tendsto (fun X : ℝ => 1 / Real.sqrt ⌊X⌋₊) atTop (𝓝 0) := by
    simpa only [one_div, Real.sqrt_inv, Real.sqrt_zero] using hi.sqrt
  have hb : Tendsto (fun X : ℝ => 3 * K / Real.sqrt ⌊X⌋₊ + density M / (⌊X⌋₊ : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, mul_one_div] using (hs.const_mul (3 * K)).add (hi.const_mul (density M))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hb
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  simpa only [Real.norm_eq_abs] using jSum_log_error_floor hK hE hX

theorem tendsto_jSum_sub_log {M : ℕ} (hM : 0 < M) :
    Tendsto (fun X : ℝ => jSum M X - density M * Real.log X)
      atTop (𝓝 (jLogConstant M)) :=
  tendsto_jSum_sub_log_of_count_error (jCountErrorConstant_nonneg M)
    (fun n _ => jResidual_bound_unconditional hM n)

theorem tendsto_jSum_sub_log_nat {M : ℕ} (hM : 0 < M) :
    Tendsto (fun N : ℕ => jSum M (N : ℝ) - density M * Real.log N)
      atTop (𝓝 (jLogConstant M)) :=
  (tendsto_jSum_sub_log hM).comp tendsto_natCast_atTop_atTop

/-- Any independently evaluated logarithmic constant must equal the series constant. -/
theorem jLogConstant_eq_of_tendsto {M : ℕ} (hM : 0 < M) {L : ℝ}
    (hL : Tendsto (fun X : ℝ => jSum M X - density M * Real.log X) atTop (𝓝 L)) :
    jLogConstant M = L :=
  tendsto_nhds_unique (tendsto_jSum_sub_log hM) hL

theorem tendsto_jSum_210_sub_log :
    Tendsto (fun X : ℝ => jSum 210 X - (8 / 35 : ℝ) * Real.log X)
      atTop (𝓝 (jLogConstant 210)) := by
  simpa only [density_210] using tendsto_jSum_sub_log (by norm_num : 0 < 210)

end BrunTitchmarsh
