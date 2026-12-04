import TwinJacobsthal.MillsSixSieve
import TwinJacobsthal.MillsCutoffGrowth

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

/-- A single family of certified candidates supplies both quantities in
the finite count. The interval length and small-prime conditions are proved. -/
theorem mills_raw_count_of_six_candidate_estimates {β A : ℝ} (hβ : 1 < β)
    (hA : 0 < A) (r h : ℕ)
    (C : ∀ x : ℝ, BuchstabCandidate false (millsSixPrimes (millsPaperRoughCutoff β r x)))
    (hm : ∀ᶠ x : ℝ in atTop, A / (Real.log x)^2 ≤ ((C x).main : ℝ))
    (he : (fun x : ℝ => ((C x).rootError : ℝ)) =o[atTop] powerLogScale (β - 1)) :
    ∀ᶠ x : ℝ in atTop, (β * A / 24) * powerLogScale (β - 1) x ≤
      ((millsRoughPairs β r h x).card : ℝ) := by
  have hb0 : 0 < β := by linarith
  have hc : 0 < β * A / 24 := by positivity
  filter_upwards [hm, he.bound hc, millsSixLength_eventually_lower hβ h,
    eventually_gt_atTop (1 : ℝ)] with x hm he hlen hx
  have hp := powerLogScale_pos (β - 1) hx
  simp only [Real.norm_eq_abs, abs_of_pos hp] at he
  have herr : ((C x).rootError : ℝ) ≤ (β * A / 24) * powerLogScale (β - 1) x :=
    (le_abs_self _).trans he
  have hmain : (β * A / 12) * powerLogScale (β - 1) x ≤
      (millsSixLength β h x : ℝ) * ((C x).main : ℝ) := by
    calc
      (β * A / 12) * powerLogScale (β - 1) x =
          ((β / 12) * x ^ (β - 1)) * (A / (Real.log x)^2) := by
            unfold powerLogScale
            ring
      _ ≤ (millsSixLength β h x : ℝ) * ((C x).main : ℝ) :=
        mul_le_mul hlen hm (by positivity) (Nat.cast_nonneg _)
  have hfinite : (millsSixLength β h x : ℝ) * ((C x).main : ℝ) -
      ((C x).rootError : ℝ) ≤ ((millsRoughPairs β r h x).card : ℝ) := by
    exact_mod_cast millsRoughPairs_lower_of_six_candidate hβ.le
      (by linarith : 0 ≤ x) r h (C x)
  nlinarith

/-- Quantitative hypotheses at the manuscript's actual cutoff suffice.
In particular, the remainder is measured at the max/log cutoff itself. -/
theorem mills_raw_count_of_cutoff_candidate_estimates {r : ℕ} (hr : 4 ≤ r) {β A : ℝ}
    (hβ : millsSieveThreshold r < β) (hA : 0 < A) (h : ℕ)
    (C : ∀ x : ℝ, BuchstabCandidate false (millsSixPrimes (millsPaperRoughCutoff β r x)))
    (hm : ∀ᶠ x : ℝ in atTop,
      A / (Real.log (millsPaperRoughCutoff β r x))^2 ≤ ((C x).main : ℝ))
    (he : (fun x : ℝ => ((C x).rootError : ℝ)) =O[atTop]
      (fun x : ℝ => millsPaperRoughCutoff β r x ^ (277 / 64 : ℝ))) :
    ∀ᶠ x : ℝ in atTop,
      (β * (A / (2 * (β / ((r : ℝ) + 1)))^2) / 24) * powerLogScale (β - 1) x ≤
        ((millsRoughPairs β r h x).card : ℝ) := by
  have hb : 1 < β := (millsSieveThreshold_gt_one hr).trans hβ
  have ha : 0 < A / (2 * (β / ((r : ℝ) + 1)))^2 := by positivity
  apply mills_raw_count_of_six_candidate_estimates hb ha r h C
  · filter_upwards [mills_cutoff_log_main_transfer hb.le hA r, hm] with x hx hm
    exact hx.trans hm
  · exact he.trans_isLittleO (millsPaperRoughCutoff_sieve_power_isLittleO hr hβ)

theorem mills_odd_constants_of_cutoff_candidate_estimates {r : ℕ} (hr : 4 ≤ r) {β A : ℝ}
    (hβ : millsSieveThreshold r < β) (hA : 0 < A) (h : ℕ)
    (C : ∀ x : ℝ, BuchstabCandidate false (millsSixPrimes (millsPaperRoughCutoff β r x)))
    (hm : ∀ᶠ x : ℝ in atTop,
      A / (Real.log (millsPaperRoughCutoff β r x))^2 ≤ ((C x).main : ℝ))
    (he : (fun x : ℝ => ((C x).rootError : ℝ)) =O[atTop]
      (fun x : ℝ => millsPaperRoughCutoff β r x ^ (277 / 64 : ℝ))) :
    ¬ (millsOddPairedConstants β r h).Countable := by
  have hb : 1 < β := (millsSieveThreshold_gt_one hr).trans hβ
  have hc : 0 < β * (A / (2 * (β / ((r : ℝ) + 1)))^2) / 24 := by positivity
  exact mills_oddPairedConstants_uncountable hb hc r h
    (mills_raw_count_of_cutoff_candidate_estimates hr hβ hA h C hm he)

theorem mills_squarefree_constants_of_cutoff_candidate_estimates {r : ℕ} (hr : 4 ≤ r)
    {β A : ℝ} (hβ : millsCorrectedThreshold r < β) (hA : 0 < A) (h : ℕ)
    (C : ∀ x : ℝ, BuchstabCandidate false (millsSixPrimes (millsPaperRoughCutoff β r x)))
    (hm : ∀ᶠ x : ℝ in atTop,
      A / (Real.log (millsPaperRoughCutoff β r x))^2 ≤ ((C x).main : ℝ))
    (he : (fun x : ℝ => ((C x).rootError : ℝ)) =O[atTop]
      (fun x : ℝ => millsPaperRoughCutoff β r x ^ (277 / 64 : ℝ))) :
    ¬ (millsPairedConstants β r h).Countable := by
  have hs : millsSieveThreshold r < β := (le_max_right _ _).trans_lt hβ
  have hb : 1 < β := (millsSieveThreshold_gt_one hr).trans hs
  have hc : 0 < β * (A / (2 * (β / ((r : ℝ) + 1)))^2) / 24 := by positivity
  exact mills_pairedConstants_uncountable hr hβ hc h
    (mills_raw_count_of_cutoff_candidate_estimates hr hs hA h C hm he)

end
end TwinJacobsthal
