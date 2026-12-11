import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Bernstein Small-Variance Gain: When σ² ≤ 1/12 and t ≤ 1, 2 σ² + 2 t / 3 ≤ 5/6 < 2 (Beats Hoeffding Denominator!)
CrowdSharp Structural Lemma `lemma-prob-bernstein-dominates-hoeffding-small-var` (Probabilistic Combinatorics & Percolation — `summit-concentration-toolkit`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-bernstein-dominates-hoeffding-small-var`. -/
def prob_bernstein_dominates_hoeffding_small_var : Prop :=
  2 * ((1 : ℝ) / 12) + 2 * 1 / 3 = 5 / 6 ∧ (5 : ℝ) / 6 < 2

theorem target_lemma : prob_bernstein_dominates_hoeffding_small_var := by
  norm_num [prob_bernstein_dominates_hoeffding_small_var]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
