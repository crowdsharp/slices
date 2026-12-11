import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Browder–HHR–Lin–Wang–Xu Six Kervaire Dimensions Identity (2^{j+1} − 2 for j=1..6 Yields {2, 6, 14, 30, 62, 126} Summing to 240, with Next j=7 at 254!)
CrowdSharp Stage 0 structural lemma `lemma-top-kervaire-browder-six-dimensions-arithmetic` feeding `summit-algebraic-topology-homotopy-ktheory-cobordism-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-top-kervaire-browder-six-dimensions-arithmetic`. -/
def lemma_statement : Prop :=
  (((2 : ℝ) ^ 2 - 2 = 2) ∧ ((2 : ℝ) ^ 3 - 2 = 6) ∧ ((2 : ℝ) ^ 4 - 2 = 14) ∧ ((2 : ℝ) ^ 5 - 2 = 30) ∧ ((2 : ℝ) ^ 6 - 2 = 62) ∧ ((2 : ℝ) ^ 7 - 2 = 126)) ∧ ((2 : ℝ) + 6 + 14 + 30 + 62 + 126 = 240) ∧ (2 * (126 : ℝ) + 2 = 254)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
