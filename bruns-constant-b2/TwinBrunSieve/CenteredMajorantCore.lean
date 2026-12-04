import TwinBrunSieve.AffineFourier
import TwinBrunSieve.SpatialMajorantCore

/-! Generic reusable proofs extracted without changing declarations or proof bodies. -/
namespace TwinBrunSieve
open MeasureTheory Set
open scoped FourierTransform

/-- The sole normalized family needed: centered intervals, bandwidth one. -/
def CenteredUnitMajorants (c : ℝ) : Prop :=
  ∀ ℓ : ℝ, 0 ≤ ℓ → ∃ G : ℝ → ℂ,
    Continuous G ∧ Integrable G ∧
    (∀ ξ, 1 ≤ |ξ| → 𝓕 G ξ = 0) ∧
    (∫ u : ℝ, ‖G u‖^2) ≤ ℓ+c ∧
    ∀ u ∈ Icc (-ℓ/2) (ℓ/2), 1 ≤ (G u).re

/-- The explicit affine image of a normalized majorant has all five required
properties, including majorization of both endpoints when the length is zero. -/
theorem centered_majorant_affine {G : ℝ → ℂ} {c L δ t : ℝ}
    (hδ : 0 < δ) (hc : Continuous G) (hi : Integrable G)
    (hs : ∀ ξ, 1 ≤ |ξ| → 𝓕 G ξ = 0)
    (he : (∫ u : ℝ, ‖G u‖^2) ≤ δ*L+c)
    (hm : ∀ u ∈ Icc (-(δ*L)/2) (δ*L/2), 1 ≤ (G u).re) :
    let F : ℝ → ℂ := fun x => G (δ*(x-(t+L/2)))
    Continuous F ∧ Integrable F ∧
    (∀ ξ, δ ≤ |ξ| → 𝓕 F ξ = 0) ∧
    (∫ u : ℝ, ‖F u‖^2) ≤ L+c/δ ∧
    ∀ u ∈ Icc t (t+L), 1 ≤ (F u).re := by
  dsimp only
  refine ⟨continuous_affine_pullback hc _ _, integrable_affine_pullback hi hδ.ne' _,
    ?_, ?_, ?_⟩
  · simpa only [mul_one] using bandlimited_affine hδ hs (t+L/2)
  · rw [spatial_energy_affine G hδ]
    calc
      δ⁻¹*(∫ u : ℝ, ‖G u‖^2) ≤ δ⁻¹*(δ*L+c) :=
        mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hδ.le)
      _ = L+c/δ := by field_simp; ring
  · intro u hu
    apply hm
    constructor <;> nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hu.1),
      mul_nonneg hδ.le (sub_nonneg.mpr hu.2)]

/-- Centered unit-bandwidth existence is equivalent to arbitrary intervals
and positive bandwidths, with precisely the same energy constant. -/
theorem intervalSpatialMajorants_iff_centered (c : ℝ) :
    IntervalSpatialMajorants c ↔ CenteredUnitMajorants c := by
  constructor
  · intro h ℓ hℓ
    obtain ⟨G,hc,hi,hs,he,hm⟩ := h (-ℓ/2) ℓ hℓ 1 zero_lt_one
    refine ⟨G,hc,hi,hs,?_,?_⟩
    · simpa only [div_one] using he
    · intro u hu
      apply hm u
      constructor
      · exact hu.1
      · linarith [hu.2]
  · intro h t L hL δ hδ
    obtain ⟨G,hc,hi,hs,he,hm⟩ := h (δ*L) (mul_nonneg hδ.le hL)
    exact ⟨fun x => G (δ*(x-(t+L/2))),
      centered_majorant_affine hδ hc hi hs he hm⟩

/-- The normalized spatial construction also suffices for the Fourier-energy
version of the sieve, by the already proved Parseval identity. -/
theorem intervalFourierMajorants_iff_centered (c : ℝ) :
    IntervalFourierMajorants c ↔ CenteredUnitMajorants c :=
  (intervalFourierMajorants_iff_spatial c).trans (intervalSpatialMajorants_iff_centered c)

end TwinBrunSieve
