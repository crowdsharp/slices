import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Universal Balanced-Pair Linear-Extension Probability Floor δ (BFT: (5−√5)/10 ≈ 0.2764; Conjectured 1/3) (`poset-balanced-pair-probability-floor`):
    Universal lower bound C on min(P(x < y), P(y < x)) across all finite non-total posets (Kahn–Saks 3/11 ≈ 0.2727, BFT (5−√5)/10 ≈ 0.2764, conjectured 1/3). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ C ≤ (5 - Real.sqrt 5) / 10

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (27639320225002103 / 100000000000000000) := by
  refine ⟨by norm_num, ?_⟩
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn : (0 : ℝ) ≤ 2236067977499789697 / 1000000000000000000 := by norm_num
  have hu : Real.sqrt 5 ≤ (2236067977499789697 : ℝ) / 1000000000000000000 := by
    by_contra! h
    have hs := pow_lt_pow_left₀ h hn (n := 2) (by decide)
    norm_num at hs
  linarith only [hu]
end SharpBounds

#print axioms SharpBounds.target_bound
