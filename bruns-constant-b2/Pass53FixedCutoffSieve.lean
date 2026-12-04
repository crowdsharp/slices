import TwinBrunSieve.IntervalFourierMajorantsCore
import Pass52CutoffRepair

namespace TwinBrunSieve.Certificate53
open MeasureTheory Set
open scoped BigOperators FourierTransform

/-- The generic fixed-cutoff sieve uses the majorant hypothesis at each Farey radius. -/
theorem fixedCutoff_interval_card_of_majorants {c Q t L : ℝ}
    (hM : IntervalFourierMajorants c) (hc : 0 < c) (hQ : 1 ≤ Q) (hL : 0 ≤ L)
    (s : Finset ℤ) (hinterval : ∀ n ∈ s, (n : ℝ) ∈ Icc t (t+L))
    (hsieve : ∀ n ∈ s, modSixSifted Q n) :
    (s.card : ℝ) ≤ 1/(∑ q ∈ Finset.Icc 1 ⌊Q⌋₊,
      (fiveRoughSieve q : ℝ)/(L+c/fareyRadiusStar Q q)) := by
  classical
  have hδ : ∀ q ∈ fiveRoughModuli Q, 0 < fareyRadiusStar Q q := by
    intro q hq
    apply fareyRadiusStar_pos
    · exact_mod_cast (Nat.succ_le_iff.mp (mem_fiveRoughModuli.mp hq).1)
    · exact fiveRoughModuli_le_cutoff (by linarith) hq
  let F : ℕ → ℝ → ℂ := fun q =>
    if hq : q ∈ fiveRoughModuli Q then
      Classical.choose (hM t L hL _ (hδ q hq)) else 0
  have hF : ∀ q ∈ fiveRoughModuli Q,
      Continuous (F q) ∧ Integrable (F q) ∧
      (∀ ξ, fareyRadiusStar Q q ≤ |ξ| → 𝓕 (F q) ξ = 0) ∧
      (∫ ξ : ℝ, ‖𝓕 (F q) ξ‖^2) ≤ L+c/fareyRadiusStar Q q ∧
      ∀ u ∈ Icc t (t+L), 1 ≤ (F q u).re := by
    intro q hq
    simp only [F,dif_pos hq]
    exact Classical.choose_spec (hM t L hL _ (hδ q hq))
  exact fiveRough_interval_card_from_bandlimited hQ hL hc s hinterval F
    (fun q hq => (hF q hq).1) (fun q hq => (hF q hq).2.1)
    (fun q hq => (hF q hq).2.2.1) (fun q hq => (hF q hq).2.2.2.1)
    (fun q hq => (hF q hq).2.2.2.2) hsieve

end TwinBrunSieve.Certificate53
