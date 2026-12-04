import Subcubic.BTJArithmetic
import BrunTitchmarsh.AbelSquareRootTail
import BrunTitchmarsh.HarmonicLogError
import BrunTitchmarsh.JHarmonicEnvelope
import BrunTitchmarsh.JPartialSummation

/-! Pass93 compatibility names for the native Brun–Titchmarsh proofs. -/
namespace Subcubic.Wheel210.BT
open Finset
theorem jSum_partial_summation (M N : ℕ) :
    jSum M ((N + 1 : ℕ) : ℝ) = jCount M ((N + 1 : ℕ) : ℝ) / (N + 1 : ℕ) +
      ∑ k ∈ range N, jCount M ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ)) := by
  apply BrunTitchmarsh.jSum_partial_summation <;> assumption

noncomputable alias jResidual := BrunTitchmarsh.jResidual
noncomputable alias jConstant := BrunTitchmarsh.jConstant
theorem harmonic_cast_succ (N : ℕ) :
    (harmonic (N + 1) : ℝ) = 1 + ∑ k ∈ range N, 1 / ((k + 2 : ℕ) : ℝ) := by
  apply BrunTitchmarsh.harmonic_cast_succ <;> assumption

theorem jSum_residual_identity (M N : ℕ) :
    jSum M ((N + 1 : ℕ) : ℝ) - density M * (harmonic (N + 1) : ℝ) =
      jResidual M (N + 1) / (N + 1 : ℕ) +
        ∑ k ∈ range N, jResidual M (k + 1) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ)) := by
  apply BrunTitchmarsh.jSum_residual_identity <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
noncomputable alias abelSqrtWeight := BrunTitchmarsh.abelSqrtWeight
theorem abelSqrtWeight_nonneg (n : ℕ) : 0 ≤ abelSqrtWeight n := by
  apply BrunTitchmarsh.abelSqrtWeight_nonneg <;> assumption

theorem abelSqrtWeight_le (n : ℕ) : abelSqrtWeight n ≤ 1 / ((n : ℝ) * Real.sqrt n) := by
  apply BrunTitchmarsh.abelSqrtWeight_le <;> assumption

theorem abelSqrtWeight_summable : Summable abelSqrtWeight := by
  apply BrunTitchmarsh.abelSqrtWeight_summable <;> assumption

theorem abelSqrtWeight_step {n : ℕ} (hn : 1 ≤ n) :
    abelSqrtWeight n ≤ 2 * (1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ)) := by
  apply BrunTitchmarsh.abelSqrtWeight_step <;> assumption

theorem sum_abelSqrtWeight_shift {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    (∑ k ∈ range K, abelSqrtWeight (k + N)) ≤
      2 * (1 / Real.sqrt N - 1 / Real.sqrt (K + N : ℕ)) := by
  apply BrunTitchmarsh.sum_abelSqrtWeight_shift <;> assumption

theorem abelSqrtWeight_tail {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : ℕ, abelSqrtWeight (k + N)) ≤ 2 / Real.sqrt N := by
  apply BrunTitchmarsh.abelSqrtWeight_tail <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
open Finset
theorem jResidual_term_bound {M : ℕ} {K : ℝ}
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n) {n : ℕ} (hn : 1 ≤ n) :
    |jResidual M n / ((n : ℝ) * (n + 1 : ℕ))| ≤ K * abelSqrtWeight n := by
  apply BrunTitchmarsh.jResidual_term_bound <;> assumption

theorem jResidual_series_summable {M : ℕ} {K : ℝ}
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n) :
    Summable (fun k : ℕ => jResidual M (k + 1) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ))) := by
  apply BrunTitchmarsh.jResidual_series_summable <;> assumption

theorem jResidual_series_tail {M : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n)
    {N : ℕ} (hN : 1 ≤ N) :
    |∑' k : ℕ, jResidual M (k + N) / (((k + N : ℕ) : ℝ) * (k + N + 1 : ℕ))| ≤
      2 * K / Real.sqrt N := by
  apply BrunTitchmarsh.jResidual_series_tail <;> assumption

theorem jSum_harmonic_error {M : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ n : ℕ, 1 ≤ n → |jResidual M n| ≤ K * Real.sqrt n) {N : ℕ} (hN : 1 ≤ N) :
    |jSum M (N : ℝ) - density M * (harmonic N : ℝ) - jConstant M| ≤ 3 * K / Real.sqrt N := by
  apply BrunTitchmarsh.jSum_harmonic_error <;> assumption

theorem jResidual_210_bound (n : ℕ) :
    |jResidual 210 n| ≤ (11949 / 10000 : ℝ) * Real.sqrt n := by
  apply BrunTitchmarsh.jResidual_210_bound <;> assumption

theorem jConstant_210_summable :
    Summable (fun k : ℕ => jResidual 210 (k + 1) / (((k + 1 : ℕ) : ℝ) * (k + 2 : ℕ))) := by
  apply BrunTitchmarsh.jConstant_210_summable <;> assumption

theorem jSum_210_harmonic_error {N : ℕ} (hN : 1 ≤ N) :
    |jSum 210 (N : ℝ) - (8 / 35 : ℝ) * (harmonic N : ℝ) - jConstant 210| ≤
      (35847 / 10000 : ℝ) / Real.sqrt N := by
  apply BrunTitchmarsh.jSum_210_harmonic_error <;> assumption

theorem jSum_210_lower_log {X : ℝ} (hX : 1 ≤ X) :
    (8 / 35 : ℝ) * Real.log X + jConstant 210 -
      (35847 / 10000 : ℝ) / Real.sqrt ⌊X⌋₊ ≤ jSum 210 X := by
  apply BrunTitchmarsh.jSum_210_lower_log <;> assumption

end Subcubic.Wheel210.BT
namespace Subcubic.Wheel210.BT
theorem harmonic_sub_log_gamma_bounds {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ (harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant ∧
      (harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant ≤ 1 / (N : ℝ) := by
  apply BrunTitchmarsh.harmonic_sub_log_gamma_bounds <;> assumption

theorem harmonic_sub_log_gamma_abs {N : ℕ} (hN : 1 ≤ N) :
    |(harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant| ≤ 1 / (N : ℝ) := by
  apply BrunTitchmarsh.harmonic_sub_log_gamma_abs <;> assumption

theorem harmonic_floor_sub_log_gamma_abs {X : ℝ} (hX : 1 ≤ X) :
    |(harmonic ⌊X⌋₊ : ℝ) - Real.log X - Real.eulerMascheroniConstant| ≤
      1 / (⌊X⌋₊ : ℝ) := by
  apply BrunTitchmarsh.harmonic_floor_sub_log_gamma_abs <;> assumption

end Subcubic.Wheel210.BT
