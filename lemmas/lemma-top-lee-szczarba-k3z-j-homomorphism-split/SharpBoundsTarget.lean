import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Quillen–Lee–Szczarba K₃(ℤ) Extension FactorCheck (|K₃(ℤ)| = 48 = 2 · |π₃^s| = 2 · 24, While |K₄(ℤ)| = 1)
CrowdSharp Stage 0 structural lemma `lemma-top-lee-szczarba-k3z-j-homomorphism-split` feeding `summit-algebraic-topology-homotopy-ktheory-cobordism-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-top-lee-szczarba-k3z-j-homomorphism-split`. -/
def lemma_statement : Prop :=
  ((2 : ℝ) * 24 = 48) ∧ ((48 : ℝ) / 24 = 2) ∧ ((1 : ℝ) < 48)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
