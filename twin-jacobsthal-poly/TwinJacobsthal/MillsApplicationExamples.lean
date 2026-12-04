import TwinJacobsthal.MillsOddConstants

open Filter Topology
namespace TwinJacobsthal
noncomputable section

/-- At the formerly problematic β=3/2 boundary, the ordinary odd P₁₂
conclusion follows from the raw count; no squarefreeness is asserted. -/
theorem mills_P12_three_halves_odd_constants {c : ℝ} (hc : 0 < c) (h : ℕ)
    (hraw : ∀ᶠ x : ℝ in atTop, c * powerLogScale ((3 / 2 : ℝ) - 1) x ≤
      ((millsRoughPairs (3 / 2) 12 h x).card : ℝ)) :
    ¬ (millsOddPairedConstants (3 / 2) 12 h).Countable :=
  mills_oddPairedConstants_uncountable_paper (by norm_num)
    mills_original_condition_twelve hc h hraw

/-- Cubic iteration in the squarefree P₆ class, still conditional on the
same concrete interval-sieve lower bound. -/
theorem mills_P6_cubic_squarefree_constants {c : ℝ} (hc : 0 < c) (h : ℕ)
    (hraw : ∀ᶠ x : ℝ in atTop, c * powerLogScale (3 - 1) x ≤
      ((millsRoughPairs 3 6 h x).card : ℝ)) :
    ¬ (millsPairedConstants 3 6 h).Countable := by
  apply mills_pairedConstants_uncountable (by norm_num : 4 ≤ 6) ?_ hc h hraw
  norm_num [millsCorrectedThreshold, millsSieveThreshold, max_lt_iff]

end
end TwinJacobsthal
