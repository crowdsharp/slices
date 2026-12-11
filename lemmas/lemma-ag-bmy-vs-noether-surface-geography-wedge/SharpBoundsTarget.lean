import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Surface Geography Wedge Consistency (2 p_g − 4 ≤ 9(1 + p_g) − 36 ⇔ 5 ≤ p_g or K² Window Non-Empty for p_g ≥ 4)
CrowdSharp Stage 0 structural lemma `lemma-ag-bmy-vs-noether-surface-geography-wedge` feeding `summit-birational-mmp-enumerative-sheaf-ag-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-bmy-vs-noether-surface-geography-wedge`. -/
def lemma_statement : Prop :=
  ∀ pg : ℝ, 4 ≤ pg → 2 * pg - 4 ≤ 9 * (1 + pg) - 36

theorem target_lemma : lemma_statement := by
  intro pg hpg
  linarith

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
