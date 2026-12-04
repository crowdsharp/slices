import TwinBrunSieve.FixedCutoffBandlimitedSieve

/-! Generic reusable proofs extracted without changing declarations or proof bodies. -/
namespace TwinBrunSieve
open MeasureTheory Set
open scoped BigOperators FourierTransform
set_option maxHeartbeats 2000000

/-- The remaining analytic obligation. The energy is that of the actual Fourier
transform; no Plancherel theorem or majorant existence is silently assumed. -/
def IntervalFourierMajorants (c : ℝ) : Prop :=
  ∀ (t L : ℝ), 0 ≤ L → ∀ δ : ℝ, 0 < δ → ∃ F : ℝ → ℂ,
    Continuous F ∧ Integrable F ∧
    (∀ ξ, δ ≤ |ξ| → 𝓕 F ξ = 0) ∧
    (∫ ξ : ℝ, ‖𝓕 F ξ‖^2) ≤ L+c/δ ∧
    ∀ u ∈ Icc t (t+L), 1 ≤ (F u).re

end TwinBrunSieve
