import TwinJacobsthal.MillsIntervalIndex

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

theorem constant_isLittleO_powerLogScale {b : ℝ} (hb : 0 < b) (C : ℝ) :
    (fun _ : ℝ => C) =o[atTop] powerLogScale b := by
  simpa only [Real.rpow_zero, mul_one] using
    (power_isLittleO_powerLogScale 0 b hb).const_mul_left C

/-- Trimming the upper endpoint preserves any smaller positive count constant. -/
theorem mills_raw_count_of_starting_count {β c d : ℝ} (hβ : 1 < β)
    (hd : d < c) (r h : ℕ)
    (hraw : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤
      ((millsStartingRoughPairs β r h x).card : ℝ)) :
    ∀ᶠ x : ℝ in atTop, d * powerLogScale (β - 1) x ≤
      ((millsRoughPairs β r h x).card : ℝ) := by
  have he := (constant_isLittleO_powerLogScale (by linarith : 0 < β - 1)
    (2 * h)).bound (sub_pos.mpr hd)
  filter_upwards [hraw, he, eventually_gt_atTop (1 : ℝ)] with x hx he hx1
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * h),
    abs_of_pos (powerLogScale_pos (β - 1) hx1)] at he
  have ht : ((millsStartingRoughPairs β r h x).card : ℝ) ≤
      (millsRoughPairs β r h x).card + 2 * h := by
    exact_mod_cast millsStartingRoughPairs_card_le_pair_add_shift (by linarith : 0 ≤ x) r h
  nlinarith

theorem mills_odd_constants_of_starting_count {β c : ℝ} (hβ : 1 < β)
    (hc : 0 < c) (r h : ℕ)
    (hraw : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤
      ((millsStartingRoughPairs β r h x).card : ℝ)) :
    ¬ (millsOddPairedConstants β r h).Countable :=
  mills_oddPairedConstants_uncountable hβ (by linarith : 0 < c / 2) r h
    (mills_raw_count_of_starting_count hβ (by linarith : c / 2 < c) r h hraw)

theorem mills_squarefree_constants_of_starting_count {r : ℕ} (hr : 4 ≤ r) {β c : ℝ}
    (hβ : millsCorrectedThreshold r < β) (hc : 0 < c) (h : ℕ)
    (hraw : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤
      ((millsStartingRoughPairs β r h x).card : ℝ)) :
    ¬ (millsPairedConstants β r h).Countable := by
  have hb : 3 / 2 < β := (le_max_left _ _).trans_lt hβ
  exact mills_pairedConstants_uncountable hr hβ (by linarith : 0 < c / 2) h
    (mills_raw_count_of_starting_count (by linarith) (by linarith : c / 2 < c) r h hraw)

end
end TwinJacobsthal
