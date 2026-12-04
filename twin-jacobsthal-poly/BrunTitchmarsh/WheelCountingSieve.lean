import BrunTitchmarsh.ManuscriptSelberg
import BrunTitchmarsh.OriginTransfer
import BrunTitchmarsh.WheelAsymptoticParameters

/-! Prime-counting sieve envelopes for every positive wheel. The coarse cutoff
M+1 safely exceeds every prime divisor of M; it affects only the eventual
threshold, not the asymptotic constant. -/
namespace BrunTitchmarsh
open Finset

noncomputable def wheelNormalizedJ (M : ℕ) (W : ℝ) : ℝ := jSum M W / density M

noncomputable def wheelNormalizedUpsilon (M : ℕ) (W : ℝ) : ℝ :=
  upsilonSum M W / density M

theorem wheelNormalizedJ_pos {M : ℕ} (hM : 0 < M) {W : ℝ} (hW : 1 ≤ W) :
    0 < wheelNormalizedJ M W := div_pos (jSum_pos hW) (density_pos hM)

theorem wheel_normalized_ratio {M : ℕ} (hM : 0 < M) (W : ℝ) :
    wheelNormalizedUpsilon M W / wheelNormalizedJ M W = upsilonSum M W / jSum M W := by
  unfold wheelNormalizedUpsilon wheelNormalizedJ
  exact div_div_div_cancel_right₀ (density_pos hM).ne' _ _

theorem primeInterval_subset_sifted_wheel {M : ℕ} (hM : 0 < M) {W x y : ℝ}
    (hW : (M : ℝ)+1 ≤ W) (hx : W ≤ x) :
    primeInterval x y ⊆ siftedSet (wheelInterval M x (x+y)) (sieveSupport M ⌊W⌋₊) := by
  have hx0 : 0 ≤ x := by have := Nat.cast_nonneg (α := ℝ) M; linarith
  intro p hp
  obtain ⟨hprime,hl,hu⟩ := mem_primeInterval.mp hp
  have hMp : M < p := by exact_mod_cast (show (M : ℝ) < p by linarith)
  apply mem_filter.mpr
  constructor
  · rw [mem_wheelInterval hx0 (by linarith : 0 ≤ x+y)]
    exact ⟨hl,hu,prime_coprime_of_factors_le hprime
      (fun q _ hd => Nat.le_of_dvd hM hd) hMp⟩
  · intro d hd hdp
    have hdW := (mem_sieveSupport.mp hd).1
    rcases (Nat.dvd_prime hprime).mp hdp with h | h
    · exact h
    · subst d
      have hpW : (p : ℝ) ≤ W := (Nat.le_floor_iff (by have := Nat.cast_nonneg (α := ℝ) M; linarith)).mp hdW
      linarith

theorem primeCounting_sharp_wheel_far_origin {M : ℕ} (hM : 0 < M) {W x y : ℝ}
    (hW : (M : ℝ)+1 ≤ W) (hx : W ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ y / wheelNormalizedJ M W +
      wheelRhoReal M * (wheelNormalizedUpsilon M W / wheelNormalizedJ M W)^2 := by
  have hW1 : 1 ≤ W := by have := Nat.cast_nonneg (α := ℝ) M; linarith
  have hx0 : 0 ≤ x := by linarith
  have hc : ((primeInterval x y).card : ℝ) ≤
      ((siftedSet (wheelInterval M x (x+y)) (sieveSupport M ⌊W⌋₊)).card : ℝ) := by
    exact_mod_cast card_le_card (primeInterval_subset_sifted_wheel hM hW hx)
  have h := hc.trans (sharp_wheel_selberg_real hM hW1 hx0 hy)
  rw [primeInterval_card_eq_primeCounting_sub hx0 hy] at h
  rw [wheel_normalized_ratio hM]
  convert h using 1
  unfold wheelNormalizedJ
  field_simp
  ring

theorem primeCounting_sharp_wheel_all_origins {M : ℕ} (hM : 0 < M) {W x y : ℝ}
    (hW : (M : ℝ)+1 ≤ W) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ y / wheelNormalizedJ M W +
      wheelRhoReal M * (wheelNormalizedUpsilon M W / wheelNormalizedJ M W)^2 + W := by
  have hw : 0 ≤ W := by have := Nat.cast_nonneg (α := ℝ) M; linarith
  by_cases hx : W ≤ x
  · exact (primeCounting_sharp_wheel_far_origin hM hW hx hy).trans (le_add_of_nonneg_right hw)
  · exact (intervalPrimeCount_le_shifted hw (le_of_not_ge hx) hy).trans
      (add_le_add_right (primeCounting_sharp_wheel_far_origin hM hW le_rfl hy) W)

end BrunTitchmarsh
