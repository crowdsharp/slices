import TwinBrunSieve.RealLineParseval
import TwinBrunSieve.IntervalFourierMajorantsCore

/-! Generic reusable proofs extracted without changing declarations or proof bodies. -/
namespace TwinBrunSieve
open MeasureTheory Set
open scoped FourierTransform

def IntervalSpatialMajorants (c : ℝ) : Prop :=
  ∀ (t L : ℝ), 0 ≤ L → ∀ δ : ℝ, 0 < δ → ∃ F : ℝ → ℂ,
    Continuous F ∧ Integrable F ∧
    (∀ ξ, δ ≤ |ξ| → 𝓕 F ξ = 0) ∧
    (∫ u : ℝ, ‖F u‖^2) ≤ L+c/δ ∧
    ∀ u ∈ Icc t (t+L), 1 ≤ (F u).re

/-- The spatial and Fourier energy formulations are equivalent, with no added
square-integrability or transform-integrability assumptions. -/
theorem intervalFourierMajorants_iff_spatial (c : ℝ) :
    IntervalFourierMajorants c ↔ IntervalSpatialMajorants c := by
  constructor
  · intro h t L hL δ hδ
    obtain ⟨F,hc,hi,hs,he,hm⟩ := h t L hL δ hδ
    refine ⟨F,hc,hi,hs,?_,hm⟩
    rwa [bandlimited_parseval hc hi hs] at he
  · intro h t L hL δ hδ
    obtain ⟨F,hc,hi,hs,he,hm⟩ := h t L hL δ hδ
    refine ⟨F,hc,hi,hs,?_,hm⟩
    rwa [bandlimited_parseval hc hi hs]

end TwinBrunSieve
