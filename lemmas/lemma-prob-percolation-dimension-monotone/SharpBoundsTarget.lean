import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Bond Percolation Dimensional Descent: 3D p_c(ℤ³) ≤ 0.255 < 1/3 (Bethe z=4) < 1/2 = p_c(ℤ²) < 1 = p_c(ℤ¹)
CrowdSharp Structural Lemma `lemma-prob-percolation-dimension-monotone` (Probabilistic Combinatorics & Percolation — `summit-probabilistic-thresholds-percolation-frontier`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-percolation-dimension-monotone`. -/
def prob_percolation_dimension_monotone : Prop :=
  (1 : ℝ) / 5 ≤ 255 / 1000 ∧ (255 : ℝ) / 1000 < 1 / 3 ∧ (1 : ℝ) / 3 < 1 / 2 ∧ (1 : ℝ) / 2 < 1

theorem target_lemma : prob_percolation_dimension_monotone := by
  norm_num [prob_percolation_dimension_monotone]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
