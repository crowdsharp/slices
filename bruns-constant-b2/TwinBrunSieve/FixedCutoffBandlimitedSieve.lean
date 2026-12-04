import TwinBrunSieve.BandlimitedKernel
import TwinBrunSieve.FiveRoughKernelSieveCore

/-! Generic reusable proofs extracted without changing declarations or proof bodies. -/
namespace TwinBrunSieve
open MeasureTheory Set
open scoped BigOperators FourierTransform
set_option maxHeartbeats 2000000

theorem fiveRoughModuli_radius_le_half {Q : ℝ} (hQ : 1 ≤ Q) {q : ℕ}
    (hq : q ∈ fiveRoughModuli Q) : fareyRadiusStar Q q ≤ 1/2 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (mem_fiveRoughModuli.mp hq).1
  have hqQ := fiveRoughModuli_le_cutoff (by linarith) hq
  linarith [fareyRadiusStar_double_le_one hq1 hqQ]

/-- Finite counting from the actual Fourier transforms of real-line functions. -/
theorem fiveRough_sifted_card_from_bandlimited {Q : ℝ} (hQ : 1 ≤ Q) (s : Finset ℤ)
    (F : ℕ → ℝ → ℂ) (cost : ℕ → ℝ)
    (hc : ∀ q ∈ fiveRoughModuli Q, 0 < cost q)
    (hcont : ∀ q ∈ fiveRoughModuli Q, Continuous (F q))
    (hint : ∀ q ∈ fiveRoughModuli Q, Integrable (F q))
    (hsupp : ∀ q ∈ fiveRoughModuli Q, ∀ ξ,
      fareyRadiusStar Q q ≤ |ξ| → 𝓕 (F q) ξ = 0)
    (henergy : ∀ q ∈ fiveRoughModuli Q, (∫ ξ : ℝ, ‖𝓕 (F q) ξ‖^2) ≤ cost q)
    (hmajor : ∀ q ∈ fiveRoughModuli Q, ∀ n ∈ s, 1 ≤ (F q (n : ℝ)).re)
    (hsieve : ∀ n ∈ s, modSixSifted Q n) :
    (s.card : ℝ) ≤ 1/fiveRoughCostSum Q cost := by
  classical
  let f : ℕ → C(AddCircle (1 : ℝ), ℂ) := fun q =>
    if hq : q ∈ fiveRoughModuli Q then
      bandlimitedTorusKernel (fiveRoughModuli_radius_le_half hQ hq) (F q) (hint q hq) (hsupp q hq)
    else 0
  apply fiveRough_sifted_card_from_kernels hQ s f cost hc
  · intro q hq a ha
    simp only [f,dif_pos hq]
    exact bandlimitedTorusKernel_supported _ _ _ _ a ha
  · intro q hq
    simp only [f,dif_pos hq]
    rw [bandlimitedTorusKernel_energy]
    exact henergy q hq
  · intro q hq n hn
    simp only [f,dif_pos hq]
    exact bandlimitedTorusKernel_majorizes _ _ _ (hcont q hq) _ (hmajor q hq n hn)
  · exact hsieve

/-- A continuous-span interval theorem, including length zero and endpoints.
The Fourier energy estimate is an input; its numerical constant is not assumed proved. -/
theorem fiveRough_interval_card_from_bandlimited {Q t L c : ℝ}
    (hQ : 1 ≤ Q) (hL : 0 ≤ L) (hc : 0 < c) (s : Finset ℤ)
    (hinterval : ∀ n ∈ s, (n : ℝ) ∈ Icc t (t+L))
    (F : ℕ → ℝ → ℂ)
    (hcont : ∀ q ∈ fiveRoughModuli Q, Continuous (F q))
    (hint : ∀ q ∈ fiveRoughModuli Q, Integrable (F q))
    (hsupp : ∀ q ∈ fiveRoughModuli Q, ∀ ξ,
      fareyRadiusStar Q q ≤ |ξ| → 𝓕 (F q) ξ = 0)
    (henergy : ∀ q ∈ fiveRoughModuli Q,
      (∫ ξ : ℝ, ‖𝓕 (F q) ξ‖^2) ≤ L+c/fareyRadiusStar Q q)
    (hmajor : ∀ q ∈ fiveRoughModuli Q, ∀ x ∈ Icc t (t+L), 1 ≤ (F q x).re)
    (hsieve : ∀ n ∈ s, modSixSifted Q n) :
    (s.card : ℝ) ≤ 1/(∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
      (fiveRoughSieve q : ℝ)/(L+c/fareyRadiusStar Q q)) := by
  apply fiveRough_sifted_card_from_bandlimited hQ s F (fun q => L+c/fareyRadiusStar Q q)
  · intro q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.succ_le_iff.mp (mem_fiveRoughModuli.mp hq).1)
    have hr := fareyRadiusStar_pos hq0 (fiveRoughModuli_le_cutoff (by linarith) hq)
    exact add_pos_of_nonneg_of_pos hL (div_pos hc hr)
  · exact hcont
  · exact hint
  · exact hsupp
  · exact henergy
  · intro q hq n hn
    exact hmajor q hq n (hinterval n hn)
  · exact hsieve

end TwinBrunSieve
