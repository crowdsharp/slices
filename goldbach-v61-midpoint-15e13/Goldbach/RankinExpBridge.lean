import Goldbach.ExpEvaluator

/-! Discharge the exponential-endpoint premise in the rounded Reverse-Rankin
certificate using the proved evaluator. The log(2) and domain inputs remain. -/
namespace Goldbach
namespace LogDP
open FixedPoint RankinSeries.Exponential

theorem evaluated_rankin_candidate {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {z α u W C : ℝ} (hz : 1 < z) (hα : 0 ≤ α) (hW : z^u ≤ W)
    (hC : rankinLog P (α/Real.log z) ≤ C)
    {s q : ℤ} (hs : 0 < s) (hq : 0 < q) {L E : Interval}
    (hL : Contains (s*q) L (Real.log 2)) (hE : Contains s E (C-α*u))
    (hlo : PointDomain (s*q) (E.lo*q) L) (hhi : PointDomain (s*q) (E.hi*q) L) :
    ((s-(intervalEval s q L E).hi : ℤ) : ℝ)/(s : ℝ) ≤ normalizedJ P W := by
  have hb := contains_bounds hs (intervalEval_sound hs hq hL hE hlo hhi)
  exact rounded_rankin_candidate hP hz hα hW hC le_rfl hs hb.2

theorem evaluated_rankin_inverse {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {z α u W C : ℝ} (hz : 1 < z) (hα : 0 ≤ α) (hW : z^u ≤ W)
    (hC : rankinLog P (α/Real.log z) ≤ C)
    {s q : ℤ} (hs : 0 < s) (hq : 0 < q) {L E : Interval}
    (hL : Contains (s*q) L (Real.log 2)) (hE : Contains s E (C-α*u))
    (hlo : PointDomain (s*q) (E.lo*q) L) (hhi : PointDomain (s*q) (E.hi*q) L)
    (hmargin : (intervalEval s q L E).hi < s) :
    0 < normalizedJ P W ∧
      1/normalizedJ P W ≤ (s : ℝ)/((s-(intervalEval s q L E).hi : ℤ) : ℝ) := by
  have hb := contains_bounds hs (intervalEval_sound hs hq hL hE hlo hhi)
  exact rounded_rankin_inverse hP hz hα hW hC le_rfl hs hb.2 hmargin

end LogDP
end Goldbach
