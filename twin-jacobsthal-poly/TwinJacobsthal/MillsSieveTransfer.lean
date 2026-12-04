import TwinJacobsthal.RoughPairSieve
import TwinJacobsthal.MillsIntervalGrowth

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

def millsWeightMain (β : ℝ) (r h : ℕ) (lam : ℝ → Finset ℕ → ℚ) (x : ℝ) : ℝ :=
  roughPairSieveMain (millsPaperRoughCutoff β r x) h (millsIntervalFirst β x) (lam x)

def millsWeightError (β : ℝ) (r : ℕ) (lam : ℝ → Finset ℕ → ℚ) (x : ℝ) : ℝ :=
  roughPairSieveError (millsPaperRoughCutoff β r x) (lam x)

/-- The remaining analytic obligations, expressed on the actual weights:
a positive logarithmic main term and a negligible absolute remainder imply
the required raw count. The endpoint length is proved, not assumed. -/
theorem mills_raw_count_of_weight_estimates {β A : ℝ} (hβ : 1 < β) (hA : 0 < A)
    (r h : ℕ) (lam : ℝ → Finset ℕ → ℚ)
    (hl : ∀ᶠ x : ℝ in atTop,
      SieveLower (roughSievePrimes (millsPaperRoughCutoff β r x)) (lam x))
    (hm : ∀ᶠ x : ℝ in atTop, A / (Real.log x)^2 ≤ millsWeightMain β r h lam x)
    (he : millsWeightError β r lam =o[atTop] powerLogScale (β - 1)) :
    ∀ᶠ x : ℝ in atTop, (β * A / 4) * powerLogScale (β - 1) x ≤
      ((millsRoughPairs β r h x).card : ℝ) := by
  have hb0 : 0 < β := by linarith
  have hc : 0 < β * A / 4 := by positivity
  filter_upwards [hl, hm, he.bound hc, millsPairLength_eventually_lower hβ h,
    eventually_gt_atTop (1 : ℝ)] with x hl hm he hlen hx
  have hp := powerLogScale_pos (β - 1) hx
  simp only [Real.norm_eq_abs, abs_of_pos hp] at he
  have herr : millsWeightError β r lam x ≤ (β * A / 4) * powerLogScale (β - 1) x :=
    (le_abs_self _).trans he
  have hmain : (β * A / 2) * powerLogScale (β - 1) x ≤
      (millsPairLength β h x : ℝ) * millsWeightMain β r h lam x := by
    calc
      (β * A / 2) * powerLogScale (β - 1) x =
          ((β / 2) * x ^ (β - 1)) * (A / (Real.log x)^2) := by
            unfold powerLogScale
            ring
      _ ≤ (millsPairLength β h x : ℝ) * millsWeightMain β r h lam x :=
        mul_le_mul hlen hm (by positivity) (Nat.cast_nonneg _)
  have hfinite : (millsPairLength β h x : ℝ) * millsWeightMain β r h lam x -
      millsWeightError β r lam x ≤ ((millsRoughPairs β r h x).card : ℝ) := by
    dsimp only [millsWeightMain, millsWeightError]
    exact_mod_cast millsRoughPairs_weighted_lower hβ.le (by linarith : 0 ≤ x) r h (lam x) hl
  nlinarith

theorem mills_odd_constants_of_weight_estimates {β A : ℝ} (hβ : 1 < β) (hA : 0 < A)
    (r h : ℕ) (lam : ℝ → Finset ℕ → ℚ)
    (hl : ∀ᶠ x : ℝ in atTop,
      SieveLower (roughSievePrimes (millsPaperRoughCutoff β r x)) (lam x))
    (hm : ∀ᶠ x : ℝ in atTop, A / (Real.log x)^2 ≤ millsWeightMain β r h lam x)
    (he : millsWeightError β r lam =o[atTop] powerLogScale (β - 1)) :
    ¬ (millsOddPairedConstants β r h).Countable := by
  have hb : 0 < β := by linarith
  exact mills_oddPairedConstants_uncountable hβ (by positivity : 0 < β * A / 4) r h
    (mills_raw_count_of_weight_estimates hβ hA r h lam hl hm he)

theorem mills_squarefree_constants_of_weight_estimates {r : ℕ} (hr : 4 ≤ r) {β A : ℝ}
    (hβ : millsCorrectedThreshold r < β) (hA : 0 < A) (h : ℕ)
    (lam : ℝ → Finset ℕ → ℚ)
    (hl : ∀ᶠ x : ℝ in atTop,
      SieveLower (roughSievePrimes (millsPaperRoughCutoff β r x)) (lam x))
    (hm : ∀ᶠ x : ℝ in atTop, A / (Real.log x)^2 ≤ millsWeightMain β r h lam x)
    (he : millsWeightError β r lam =o[atTop] powerLogScale (β - 1)) :
    ¬ (millsPairedConstants β r h).Countable := by
  have hb : 3 / 2 < β := (le_max_left _ _).trans_lt hβ
  have hb0 : 0 < β := by linarith
  exact mills_pairedConstants_uncountable hr hβ (by positivity : 0 < β * A / 4) h
    (mills_raw_count_of_weight_estimates (by linarith) hA r h lam hl hm he)

end
end TwinJacobsthal
