import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Kővári–Sós–Turán Exponent Ladder: 3/2 < 5/3 < 7/4 < 2 (K_{2,2} < K_{3,3} < K_{4,4} < Quadratic)
CrowdSharp Structural Lemma `lemma-exgr-kst-exponent-monotone` (Extremal & Ramsey Graph Theory — `summit-ramsey-turan-extremal-graph-frontier`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-kst-exponent-monotone`. -/
def exgr_kst_exponent_monotone : Prop :=
  (3 : ℝ) / 2 < (5 : ℝ) / 3 ∧ (5 : ℝ) / 3 < (7 : ℝ) / 4 ∧ (7 : ℝ) / 4 < 2

theorem target_lemma : exgr_kst_exponent_monotone := by
  norm_num [exgr_kst_exponent_monotone]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
