import Subcubic.BTJHarmonic
import BrunTitchmarsh.JAsymptotics
import BrunTitchmarsh.JLogEnvelope
import BrunTitchmarsh.UniversalWheelEnvelope

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
noncomputable alias jLogConstant := BrunTitchmarsh.jLogConstant
theorem jSum_floor (M : ℕ) (X : ℝ) : jSum M (⌊X⌋₊ : ℝ) = jSum M X := by
  apply BrunTitchmarsh.jSum_floor <;> assumption

theorem jSum_log_error_floor {M : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n)
    {X : ℝ} (hX : 1 ≤ X) :
    |jSum M X - density M * Real.log X - jLogConstant M| ≤
      3 * K / Real.sqrt ⌊X⌋₊ + density M / (⌊X⌋₊ : ℝ) := by
  apply BrunTitchmarsh.jSum_log_error_floor <;> assumption

theorem jSum_log_error_nat {M : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n)
    {N : ℕ} (hN : 1 ≤ N) :
    |jSum M (N : ℝ) - density M * Real.log N - jLogConstant M| ≤
      3 * K / Real.sqrt N + density M / (N : ℝ) := by
  apply BrunTitchmarsh.jSum_log_error_nat <;> assumption

theorem jSum_210_log_error_floor {X : ℝ} (hX : 1 ≤ X) :
    |jSum 210 X - (8 / 35 : ℝ) * Real.log X - jLogConstant 210| ≤
      (35847 / 10000 : ℝ) / Real.sqrt ⌊X⌋₊ + (8 / 35 : ℝ) / (⌊X⌋₊ : ℝ) := by
  apply BrunTitchmarsh.jSum_210_log_error_floor <;> assumption

theorem sqrt_floor_comparison {X : ℝ} (hX : 4 ≤ X) :
    Real.sqrt X ≤ (7 / 6 : ℝ) * Real.sqrt ⌊X⌋₊ := by
  apply BrunTitchmarsh.sqrt_floor_comparison <;> assumption

theorem sqrt_div_floor_le {X : ℝ} (hX : 4 ≤ X) :
    Real.sqrt X / (⌊X⌋₊ : ℝ) ≤ (2 / 3 : ℝ) := by
  apply BrunTitchmarsh.sqrt_div_floor_le <;> assumption

theorem jSum_210_log_error {X : ℝ} (hX : 4 ≤ X) :
    |jSum 210 X - (8 / 35 : ℝ) * Real.log X - jLogConstant 210| ≤
      (87 / 20 : ℝ) / Real.sqrt X := by
  apply BrunTitchmarsh.jSum_210_log_error <;> assumption

theorem jSum_210_log_lower {X : ℝ} (hX : 4 ≤ X) :
    (8 / 35 : ℝ) * Real.log X + jLogConstant 210 -
      (87 / 20 : ℝ) / Real.sqrt X ≤ jSum 210 X := by
  apply BrunTitchmarsh.jSum_210_log_lower <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
theorem prefixCount_nonneg (M N : ℕ) : 0 ≤ prefixCount M N := by
  apply BrunTitchmarsh.prefixCount_nonneg <;> assumption

theorem prefixCount_mono (M : ℕ) {a b : ℕ} (h : a ≤ b) :
    prefixCount M a ≤ prefixCount M b := by
  apply BrunTitchmarsh.prefixCount_mono <;> assumption

theorem scaledError_coarse_bounds {M r : ℕ} (hM : 0 < M) (hr : r < M) :
    -(mass M) * ((M : ℤ) - 1) ≤ scaledError M r ∧
      scaledError M r ≤ (M : ℤ) * mass M := by
  apply BrunTitchmarsh.scaledError_coarse_bounds <;> assumption

theorem realError_abs_le_totient {M : ℕ} (hM : 0 < M) {X : ℝ} (hX : 0 ≤ X) :
    |realError M X| ≤ (M.totient : ℝ) := by
  apply BrunTitchmarsh.realError_abs_le_totient <;> assumption

theorem squarefreeCount_error_unconditional {M : ℕ} (hM : 0 < M) {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount M X - squarefreeDensity M * X| ≤
      ((M.totient : ℝ) + 2 * density M) * Real.sqrt X := by
  apply BrunTitchmarsh.squarefreeCount_error_unconditional <;> assumption

theorem upsilonSum_error_unconditional {M : ℕ} (hM : 0 < M) {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum M W - upsilonDensity M * W| ≤
      max ((M.totient : ℝ) + 2 * density M) (squarefreeDensity M) *
        Real.sqrt W * convolutionHalfMass M := by
  apply BrunTitchmarsh.upsilonSum_error_unconditional <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Filter Topology
noncomputable alias jCountErrorConstant := BrunTitchmarsh.jCountErrorConstant
theorem jCountErrorConstant_nonneg (M : ℕ) : 0 ≤ jCountErrorConstant M := by
  apply BrunTitchmarsh.jCountErrorConstant_nonneg <;> assumption

theorem jCount_error_unconditional {M : ℕ} (hM : 0 < M) {X : ℝ} (hX : 0 ≤ X) :
    |jCount M X - density M * X| ≤ jCountErrorConstant M * Real.sqrt X := by
  apply BrunTitchmarsh.jCount_error_unconditional <;> assumption

theorem jResidual_bound_unconditional {M : ℕ} (hM : 0 < M) (n : ℕ) :
    |jResidual M n| ≤ jCountErrorConstant M * Real.sqrt n := by
  apply BrunTitchmarsh.jResidual_bound_unconditional <;> assumption

theorem jConstant_summable {M : ℕ} (hM : 0 < M) :
    Summable (fun k : ℕ => jResidual M (k + 1) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ))) := by
  apply BrunTitchmarsh.jConstant_summable <;> assumption

theorem jSum_log_error_unconditional {M : ℕ} (hM : 0 < M) {X : ℝ} (hX : 1 ≤ X) :
    |jSum M X - density M * Real.log X - jLogConstant M| ≤
      3 * jCountErrorConstant M / Real.sqrt ⌊X⌋₊ + density M / (⌊X⌋₊ : ℝ) := by
  apply BrunTitchmarsh.jSum_log_error_unconditional <;> assumption

theorem tendsto_jSum_sub_log_of_count_error {M : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n) :
    Tendsto (fun X : ℝ => jSum M X - density M * Real.log X)
      atTop (𝓝 (jLogConstant M)) := by
  apply BrunTitchmarsh.tendsto_jSum_sub_log_of_count_error <;> assumption

theorem tendsto_jSum_sub_log {M : ℕ} (hM : 0 < M) :
    Tendsto (fun X : ℝ => jSum M X - density M * Real.log X)
      atTop (𝓝 (jLogConstant M)) := by
  apply BrunTitchmarsh.tendsto_jSum_sub_log <;> assumption

theorem tendsto_jSum_sub_log_nat {M : ℕ} (hM : 0 < M) :
    Tendsto (fun N : ℕ => jSum M (N : ℝ) - density M * Real.log N)
      atTop (𝓝 (jLogConstant M)) := by
  apply BrunTitchmarsh.tendsto_jSum_sub_log_nat <;> assumption

theorem jLogConstant_eq_of_tendsto {M : ℕ} (hM : 0 < M) {L : ℝ}
    (hL : Tendsto (fun X : ℝ => jSum M X - density M * Real.log X) atTop (𝓝 L)) :
    jLogConstant M = L := by
  apply BrunTitchmarsh.jLogConstant_eq_of_tendsto <;> assumption

theorem tendsto_jSum_210_sub_log :
    Tendsto (fun X : ℝ => jSum 210 X - (8 / 35 : ℝ) * Real.log X)
      atTop (𝓝 (jLogConstant 210)) := by
  apply BrunTitchmarsh.tendsto_jSum_210_sub_log <;> assumption

end Subcubic.Wheel210.BT
