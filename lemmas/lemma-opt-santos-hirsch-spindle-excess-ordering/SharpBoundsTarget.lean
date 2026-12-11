import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Non-Hirsch Polytope Violation Slope Progression (Hirsch 1 < Santos 44/43 = 1 + 1/43 < Matschke–Santos–Weibel 21/20 = 1 + 1/20)
CrowdSharp Stage 0 structural lemma `lemma-opt-santos-hirsch-spindle-excess-ordering` feeding `summit-convex-optimization-random-matrices-highdim-stats-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-santos-hirsch-spindle-excess-ordering`. -/
def lemma_statement : Prop :=
  ((1 : ℝ) < (44 : ℝ) / 43) ∧ ((44 : ℝ) / 43 < (21 : ℝ) / 20) ∧ ((86 : ℝ) - 43 = 43)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
